// Per-row & strip-level PNG filter selection strategies.
import { deflateSync } from 'node:zlib';
import { DIST_EXTRA_BITS, distSym } from './deflate.mjs';
import { filterRow } from './png.mjs';

const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;
const HASH_MASK = HASH_SIZE - 1;
const WIN_SIZE = 32768;
const WIN_MASK = WIN_SIZE - 1;

const BASE_LEN_COST = new Float32Array(259);
for (let l = 3; l <= 258; l++) {
  const eb = l <= 10 || l === 258 ? 0 : l <= 18 ? 1 : l <= 34 ? 2 : l <= 66 ? 3 : l <= 130 ? 4 : 5;
  BASE_LEN_COST[l] = 7.5 + eb;
}

// Precompute all 5 fixed-filtered images once per form so strip/row/snapping/heuristics reuse rows in O(1)!
export function precomputeFixedRows(samples, width, height, bpp) {
  const stride = width * bpp;
  const rowSize = stride + 1;
  const total = height * rowSize;
  const all = new Array(5);
  for (let t = 0; t < 5; t++) {
    const raw = new Uint8Array(total);
    for (let y = 0; y < height; y++) {
      const at = y * rowSize;
      raw[at] = t;
      filterRow(t, samples, y * stride, y === 0 ? -1 : (y - 1) * stride, stride, bpp, raw, at + 1);
    }
    all[t] = raw;
  }
  return all;
}

export function filterFixed(samples, width, height, bpp, type) {
  const stride = width * bpp;
  const rowSize = stride + 1;
  const raw = new Uint8Array(height * rowSize);
  for (let y = 0; y < height; y++) {
    const at = y * rowSize;
    raw[at] = type;
    filterRow(type, samples, y * stride, y === 0 ? -1 : (y - 1) * stride, stride, bpp, raw, at + 1);
  }
  return raw;
}

export function filterMinsumFromPre(pre, height, rowSize) {
  const raw = new Uint8Array(height * rowSize);
  for (let y = 0; y < height; y++) {
    const at = y * rowSize;
    let bestT = 0;
    let bestS = 0x7fffffff;
    for (let t = 0; t < 5; t++) {
      const src = pre[t];
      let s = 0;
      const end = at + rowSize;
      for (let i = at + 1; i < end; i++) {
        const v = src[i];
        s += v < 128 ? v : 256 - v;
      }
      if (s < bestS) { bestS = s; bestT = t; }
    }
    raw.set(pre[bestT].subarray(at, at + rowSize), at);
  }
  return raw;
}

export function filterPairsFromPre(pre, height, rowSize) {
  const raw = new Uint8Array(height * rowSize);
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const at = y * rowSize;
    let bestT = 0;
    let bestC = 0x7fffffff;
    const end = at + rowSize;
    for (let t = 0; t < 5; t++) {
      const src = pre[t];
      stamp++;
      let n = 0;
      for (let i = at + 2; i < end; i++) {
        const pair = (src[i - 1] << 8) | src[i];
        if (seen[pair] !== stamp) {
          seen[pair] = stamp;
          n++;
        }
      }
      if (n < bestC) { bestC = n; bestT = t; }
    }
    raw.set(pre[bestT].subarray(at, at + rowSize), at);
  }
  return raw;
}

// Strip-level brute-force filter selection with optional 1-pixel-row Boundary Snapping!
// Evaluates strips of stripH rows at block scale (capturing cross-row glyph/icon/UI LZ77 matches),
// then snaps every filter transition boundary to the exact optimal pixel row!
export function filterStripBrute(pre, height, rowSize, stripH, lvl, ctxBytes, snap = true) {
  const raw = new Uint8Array(height * rowSize);
  const numStrips = Math.ceil(height / stripH);
  const stripType = new Uint8Array(numStrips);

  for (let si = 0; si < numStrips; si++) {
    const y0 = si * stripH;
    const rows = Math.min(stripH, height - y0);
    const at = y0 * rowSize;
    const end = (y0 + rows) * rowSize;
    const before = raw.subarray(Math.max(0, at - ctxBytes), at);
    const zOpts = before.length === 0 ? { level: lvl, memLevel: 9 } : { level: lvl, memLevel: 9, dictionary: before };

    let bestT = 0;
    let bestLen = Infinity;
    for (let t = 0; t < 5; t++) {
      const len = deflateSync(pre[t].subarray(at, end), zOpts).length;
      if (len < bestLen) { bestLen = len; bestT = t; }
    }
    stripType[si] = bestT;
    raw.set(pre[bestT].subarray(at, end), at);
  }

  if (!snap || stripH < 8) return raw;

  const maxWinRows = Math.min(height, stripH * 2);
  const winBuf = new Uint8Array(maxWinRows * rowSize);
  const snapLvl = stripH >= 128 ? lvl : (lvl > 3 ? 3 : lvl);
  const snapCtx = stripH >= 128 ? ctxBytes : (ctxBytes > 16384 ? 16384 : ctxBytes);

  for (let si = 0; si + 1 < numStrips; si++) {
    const fA = stripType[si], fB = stripType[si + 1];
    if (fA === fB) continue;

    const cut = (si + 1) * stripH;
    const winStart = Math.max(0, cut - stripH);
    const winEnd = Math.min(height, cut + stripH);
    const winRows = winEnd - winStart;
    const atStart = winStart * rowSize;
    const before = raw.subarray(Math.max(0, atStart - snapCtx), atStart);
    const zOpts = before.length === 0 ? { level: snapLvl, memLevel: 9 } : { level: snapLvl, memLevel: 9, dictionary: before };

    const evalSplit = (splitY) => {
      const aBytes = (splitY - winStart) * rowSize;
      const bBytes = (winEnd - splitY) * rowSize;
      if (aBytes > 0) winBuf.set(pre[fA].subarray(atStart, atStart + aBytes), 0);
      if (bBytes > 0) winBuf.set(pre[fB].subarray(splitY * rowSize, winEnd * rowSize), aBytes);
      return deflateSync(winBuf.subarray(0, winRows * rowSize), zOpts).length;
    };

    const loLim = Math.max(winStart, cut - (stripH >>> 1));
    const hiLim = Math.min(winEnd, cut + (stripH >>> 1));
    let bestY = cut, bestLen = evalSplit(cut);

    for (const step of [8, 2, 1]) {
      const sLo = step === 8 ? loLim : Math.max(loLim, bestY - step * 2);
      const sHi = step === 8 ? hiLim : Math.min(hiLim, bestY + step * 2);
      for (let y = sLo; y <= sHi; y += step) {
        if (y === bestY) continue;
        const len = evalSplit(y);
        if (len < bestLen) { bestLen = len; bestY = y; }
      }
    }

    if (bestY !== cut) {
      if (bestY > winStart) raw.set(pre[fA].subarray(atStart, bestY * rowSize), atStart);
      if (winEnd > bestY) raw.set(pre[fB].subarray(bestY * rowSize, winEnd * rowSize), bestY * rowSize);
    }
  }

  return raw;
}

// Per-row brute-force filter selection (crushes high-variation images like greyscale with mixed photo + UI).
export function filterRowBrute(pre, height, rowSize, lvl = 3, ctxBytes = 16384) {
  const raw = new Uint8Array(height * rowSize);
  for (let y = 0; y < height; y++) {
    const at = y * rowSize;
    const end = at + rowSize;
    const before = raw.subarray(Math.max(0, at - ctxBytes), at);
    const zOpts = before.length === 0 ? { level: lvl, memLevel: 9 } : { level: lvl, memLevel: 9, dictionary: before };
    let bestT = 0;
    let bestLen = Infinity;
    for (let t = 0; t < 5; t++) {
      const len = deflateSync(pre[t].subarray(at, end), zOpts).length;
      if (len < bestLen) { bestLen = len; bestT = t; }
    }
    raw.set(pre[bestT].subarray(at, end), at);
  }
  return raw;
}

// Fast incremental 32KB-window LZ77 + running-entropy per-row filter selector
// Upgraded with O(1) dist=1, dist=bpp (solid RGB/RGBA f0!), and dist=rowSize (identical row!) checks + unbiased prior.
export function filterLz77IncFromPre(pre, height, rowSize, bpp, maxChain = 8) {
  const totalBytes = height * rowSize;
  const raw = new Uint8Array(totalBytes);

  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(WIN_SIZE).fill(-1);
  const rowHead = new Int32Array(4096).fill(-1);
  const rowStamp = new Int32Array(4096);
  const rowPrev = new Int32Array(rowSize);
  let rStamp = 0;

  const litBits = new Float32Array(256).fill(8.0);
  const litFreq = new Float64Array(256).fill(1.0);
  const distSymCost = new Float32Array(30);
  for (let s = 0; s < 30; s++) distSymCost[s] = 4.2 + DIST_EXTRA_BITS[s];
  let runningTotal = 256.0;

  for (let y = 0; y < height; y++) {
    const at = y * rowSize;
    const end = at + rowSize;
    let bestT = 0;
    let bestCost = Infinity;

    for (let t = 0; t < 5; t++) {
      raw.set(pre[t].subarray(at, end), at);
      rStamp++;

      let cost = 0;
      let i = 0;

      while (i < rowSize) {
        const p = at + i;
        const b0 = raw[p];
        const maxL = end - p < 258 ? end - p : 258;
        let bestLen = 2;
        let bestDist = 0;
        let bestMatchCost = Infinity;

        if (maxL >= 3) {
          // 1. O(1) check for dist=1 (RLE), dist=bpp (solid RGB/RGBA f0!), and dist=rowSize (matching row above!)
          if (p > 0 && raw[p - 1] === b0 && raw[p + 1] === b0 && raw[p + 2] === b0) {
            let rl = 3;
            while (rl < maxL && raw[p + rl] === b0) rl++;
            bestLen = rl;
            bestDist = 1;
            bestMatchCost = BASE_LEN_COST[rl] + distSymCost[0];
          }
          if (bestLen < maxL && bpp > 1 && p >= bpp && raw[p - bpp] === b0 && raw[p - bpp + 1] === raw[p + 1] && raw[p - bpp + 2] === raw[p + 2]) {
            let rl = 3;
            while (rl < maxL && raw[p - bpp + rl] === raw[p + rl]) rl++;
            if (rl > bestLen) {
              bestLen = rl;
              bestDist = bpp;
              bestMatchCost = BASE_LEN_COST[rl] + distSymCost[distSym(bpp)];
            }
          }
          if (bestLen < maxL && y > 0 && raw[p - rowSize] === b0 && raw[p - rowSize + 1] === raw[p + 1] && raw[p - rowSize + 2] === raw[p + 2]) {
            let rl = 3;
            while (rl < maxL && raw[p - rowSize + rl] === raw[p + rl]) rl++;
            if (rl > bestLen) {
              const mc = BASE_LEN_COST[rl] + distSymCost[distSym(rowSize)];
              if (mc < bestMatchCost + (rl - bestLen) * 5.0) {
                bestLen = rl;
                bestDist = rowSize;
                bestMatchCost = mc;
              }
            }
          }

          // 2. Row-local + committed window 3-byte hash chains
          if (bestLen < 64) {
            const b1 = raw[p + 1];
            const b2 = raw[p + 2];
            const rh = ((b0 << 8) ^ (b1 << 4) ^ b2) & 4095;
            let candI = rowStamp[rh] === rStamp ? rowHead[rh] : -1;
            let steps = 0;
            while (candI >= 0 && steps < 6) {
              const dist = i - candI;
              const cp = at + candI;
              if (raw[cp + bestLen] === raw[p + bestLen] && raw[cp] === b0 && raw[cp + 1] === b1 && raw[cp + 2] === b2) {
                let l = 3;
                while (l < maxL && raw[cp + l] === raw[p + l]) l++;
                if (l > bestLen) {
                  bestLen = l;
                  bestDist = dist;
                  bestMatchCost = BASE_LEN_COST[l] + distSymCost[distSym(dist)];
                  if (l >= maxL) break;
                }
              }
              candI = rowPrev[candI];
              steps++;
            }

            if (bestLen < 48 && at > 0) {
              const h = ((b0 << 10) ^ (b1 << 5) ^ b2) & HASH_MASK;
              let cp = head[h];
              steps = 0;
              const limit = p - WIN_SIZE > 0 ? p - WIN_SIZE : 0;
              while (cp >= limit && steps < maxChain) {
                if (raw[cp + bestLen] === raw[p + bestLen] && raw[cp] === b0 && raw[cp + 1] === b1 && raw[cp + 2] === b2) {
                  let l = 3;
                  while (l < maxL && raw[cp + l] === raw[p + l]) l++;
                  const dist = p - cp;
                  const mc = BASE_LEN_COST[l] + distSymCost[distSym(dist)];
                  if (l > bestLen && mc < bestMatchCost + (l - bestLen) * 5.0) {
                    bestLen = l;
                    bestDist = dist;
                    bestMatchCost = mc;
                    if (l >= maxL) break;
                  }
                }
                const nextCp = prev[cp & WIN_MASK];
                if (nextCp >= cp) break;
                cp = nextCp;
                steps++;
              }
            }

            rowPrev[i] = rowStamp[rh] === rStamp ? rowHead[rh] : -1;
            rowStamp[rh] = rStamp;
            rowHead[rh] = i;
          }
        }

        if (bestDist > 0) {
          let litSum = 0;
          if (bestLen <= 5) {
            for (let k = 0; k < bestLen; k++) litSum += litBits[raw[p + k]];
          } else {
            litSum = bestMatchCost + 1;
          }
          if (bestMatchCost < litSum) {
            cost += bestMatchCost;
            i += bestLen;
            continue;
          }
        }

        cost += litBits[b0];
        i++;
      }

      if (cost < bestCost) {
        bestCost = cost;
        bestT = t;
      }
    }

    raw.set(pre[bestT].subarray(at, end), at);

    let runByte = -1;
    let runLen = 0;
    for (let i = 0; i < rowSize; i++) {
      const p = at + i;
      const b0 = raw[p];
      litFreq[b0] += 1;
      runningTotal += 1;
      if (b0 === runByte) runLen++;
      else { runByte = b0; runLen = 1; }
      if (runLen <= 3 && p + 2 < end) {
        const h = ((b0 << 10) ^ (raw[p + 1] << 5) ^ raw[p + 2]) & HASH_MASK;
        prev[p & WIN_MASK] = head[h];
        head[h] = p;
      }
    }

    if ((y & 3) === 3 || y < 8) {
      if (runningTotal > 131072) {
        runningTotal = 0;
        for (let b = 0; b < 256; b++) {
          litFreq[b] = litFreq[b] * 0.5 + 0.25;
          runningTotal += litFreq[b];
        }
      }
      const logTot = Math.log2(runningTotal);
      for (let b = 0; b < 256; b++) litBits[b] = logTot - Math.log2(litFreq[b]);
    }
  }

  return raw;
}
