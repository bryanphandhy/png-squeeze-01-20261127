// Pure-JS RFC 1951/1950 Zopfli-style Optimal Deflate Encoder (zero inner-loop GC).
import { adler32 } from './png.mjs';

const WIN_SIZE = 32768;
const WIN_MASK = WIN_SIZE - 1;
const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;
const HASH_MASK = HASH_SIZE - 1;

const LEN_BASE = new Int32Array([
  3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
  35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258,
]);
const LEN_EXTRA_BITS = new Uint8Array([
  0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
  3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
]);
const LEN_TO_SYM = new Uint16Array(259);
const LEN_TO_EXTRA = new Uint8Array(259);
const LEN_TO_EXTRA_VAL = new Uint8Array(259);
for (let s = 0; s < 29; s++) {
  const lo = LEN_BASE[s], hi = s < 28 ? LEN_BASE[s + 1] - 1 : 258;
  for (let l = lo; l <= hi; l++) {
    LEN_TO_SYM[l] = 257 + s;
    LEN_TO_EXTRA[l] = LEN_EXTRA_BITS[s];
    LEN_TO_EXTRA_VAL[l] = l - lo;
  }
}

const DIST_BASE = new Int32Array([
  1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
  257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
]);
export const DIST_EXTRA_BITS = new Uint8Array([
  0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
  7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13,
]);
const DIST_SYM_LOW = new Uint8Array(513);
const DIST_SYM_HIGH = new Uint8Array(257);
for (let s = 0; s < 30; s++) {
  const lo = DIST_BASE[s], hi = s < 29 ? DIST_BASE[s + 1] - 1 : 32768;
  for (let d = lo; d <= hi; d++) {
    if (d <= 512) DIST_SYM_LOW[d] = s;
    else DIST_SYM_HIGH[(d - 1) >>> 7] = s;
  }
}
export function distSym(d) {
  return d <= 512 ? DIST_SYM_LOW[d] : DIST_SYM_HIGH[(d - 1) >>> 7];
}

const CL_ORDER = new Uint8Array([16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]);
const LEN_BREAKPOINTS = new Uint16Array([22, 34, 50, 66, 98, 130, 194, 257]);

const FIXED_LL_LENS = new Uint8Array(288);
for (let i = 0; i <= 143; i++) FIXED_LL_LENS[i] = 8;
for (let i = 144; i <= 255; i++) FIXED_LL_LENS[i] = 9;
for (let i = 256; i <= 279; i++) FIXED_LL_LENS[i] = 7;
for (let i = 280; i <= 287; i++) FIXED_LL_LENS[i] = 8;
const FIXED_D_LENS = new Uint8Array(30).fill(5);

// Reusable static scratch buffers for zero-GC Package-Merge & header encoding
const pmSyms = new Int32Array(288);
const pmFreqs = new Float64Array(288);
const pmWeights = new Float64Array(15 * 576);
const pmMeta = new Int32Array(15 * 576);
const pmLevelLen = new Int32Array(15);
const pmLeafCounts = new Int32Array(288);

const evalLlLensCand = new Uint8Array(286);
const evalDLensCand = new Uint8Array(30);
const rleOptLLBuf = new Int32Array(286);
const rleOptDBuf = new Int32Array(30);
const rleGoodBuf = new Uint8Array(286);

const rleSymBuf = new Uint8Array(320);
const rleExtBuf = new Uint8Array(320);
const clFreqBuf = new Int32Array(19);
const clLensBuf = new Uint8Array(19);

// Reusable Run-Bucket BT3 + fast photo hash-chain tables (zero per-block allocation!)
const BT_HASH_SIZE = 65536;
const BT_WIN_MASK = 65535;
const gBtHead = new Int32Array(BT_HASH_SIZE);
const gBtSon = new Int32Array((BT_WIN_MASK + 1) * 2);
const gHead1 = new Int32Array(HASH_SIZE);
const gPrev1 = new Int32Array(WIN_SIZE);
const gHead2 = new Int32Array(HASH_SIZE);
const gPrev2 = new Int32Array(WIN_SIZE);
const gLastRunPos = new Int32Array(256);
const gLastPixPos = new Int32Array(4096);

export function computeBitLengths(freqs, n, maxBits, out = new Uint8Array(n)) {
  out.fill(0, 0, n);
  let m = 0;
  for (let i = 0; i < n; i++) {
    const f = freqs[i];
    if (f > 0) {
      pmSyms[m] = i;
      pmFreqs[m] = f;
      m++;
    }
  }
  if (m === 0) return out;
  if (m === 1) {
    out[pmSyms[0]] = 1;
    return out;
  }
  if (m === 2) {
    out[pmSyms[0]] = 1;
    out[pmSyms[1]] = 1;
    return out;
  }

  for (let i = 1; i < m; i++) {
    const f = pmFreqs[i];
    const s = pmSyms[i];
    let j = i - 1;
    while (j >= 0 && (pmFreqs[j] > f || (pmFreqs[j] === f && pmSyms[j] > s))) {
      pmFreqs[j + 1] = pmFreqs[j];
      pmSyms[j + 1] = pmSyms[j];
      j--;
    }
    pmFreqs[j + 1] = f;
    pmSyms[j + 1] = s;
  }

  const cap = 2 * m;
  for (let i = 0; i < m; i++) {
    pmWeights[i] = pmFreqs[i];
    pmMeta[i] = i;
  }
  pmLevelLen[0] = m;

  for (let l = 1; l < maxBits; l++) {
    const prevOff = (l - 1) * cap;
    const numPairs = pmLevelLen[l - 1] >>> 1;
    const curOff = l * cap;

    let li = 0;
    let pi = 0;
    let ci = 0;

    while (li < m && pi < numPairs) {
      const pw = pmWeights[prevOff + (pi << 1)] + pmWeights[prevOff + (pi << 1) + 1];
      const lw = pmFreqs[li];
      if (lw <= pw) {
        pmWeights[curOff + ci] = lw;
        pmMeta[curOff + ci] = li;
        li++;
      } else {
        pmWeights[curOff + ci] = pw;
        pmMeta[curOff + ci] = -(pi + 1);
        pi++;
      }
      ci++;
    }
    while (li < m) {
      pmWeights[curOff + ci] = pmFreqs[li];
      pmMeta[curOff + ci] = li;
      li++;
      ci++;
    }
    while (pi < numPairs) {
      pmWeights[curOff + ci] = pmWeights[prevOff + (pi << 1)] + pmWeights[prevOff + (pi << 1) + 1];
      pmMeta[curOff + ci] = -(pi + 1);
      pi++;
      ci++;
    }
    pmLevelLen[l] = ci;
  }

  pmLeafCounts.fill(0, 0, m);
  let take = 2 * m - 2;
  for (let l = maxBits - 1; l >= 0; l--) {
    const off = l * cap;
    let packs = 0;
    for (let i = 0; i < take; i++) {
      const v = pmMeta[off + i];
      if (v >= 0) pmLeafCounts[v]++;
      else packs++;
    }
    take = packs << 1;
    if (take === 0) break;
  }

  for (let i = 0; i < m; i++) {
    out[pmSyms[i]] = pmLeafCounts[i];
  }
  return out;
}

function buildCanonicalCodes(lens, n) {
  const blCount = new Int32Array(16);
  for (let i = 0; i < n; i++) {
    const l = lens[i];
    if (l > 0) blCount[l]++;
  }
  const nextCode = new Int32Array(16);
  let code = 0;
  for (let bits = 1; bits <= 15; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Uint16Array(n);
  for (let i = 0; i < n; i++) {
    const l = lens[i];
    if (l > 0) {
      let c = nextCode[l]++;
      let rev = 0;
      for (let b = 0; b < l; b++) {
        rev = (rev << 1) | (c & 1);
        c >>>= 1;
      }
      codes[i] = rev;
    }
  }
  return codes;
}

const FIXED_LL_CODES = buildCanonicalCodes(FIXED_LL_LENS, 288);
const FIXED_D_CODES = buildCanonicalCodes(FIXED_D_LENS, 30);

function optimizeCountsForRle(counts, len, out) {
  for (let i = 0; i < len; i++) out[i] = counts[i];
  let n = len;
  while (n > 0 && out[n - 1] === 0) n--;
  if (n === 0) return out;

  rleGoodBuf.fill(0, 0, n);
  let symbol = out[0];
  let stride = 0;
  for (let i = 0; i <= n; i++) {
    if (i === n || out[i] !== symbol) {
      if ((symbol === 0 && stride >= 5) || (symbol !== 0 && stride >= 7)) {
        for (let k = i - stride; k < i; k++) rleGoodBuf[k] = 1;
      }
      stride = 1;
      if (i < n) symbol = out[i];
    } else {
      stride++;
    }
  }

  stride = 0;
  let limit = out[0];
  let sum = 0;
  for (let i = 0; i <= n; i++) {
    if (i === n || rleGoodBuf[i] || Math.abs(out[i] - limit) >= 4) {
      if (stride >= 4 || (stride >= 3 && sum === 0)) {
        let count = Math.floor((sum + (stride >>> 1)) / stride);
        if (count < 1) count = 1;
        if (sum === 0) count = 0;
        for (let k = i - stride; k < i; k++) out[k] = count;
      }
      stride = 0;
      sum = 0;
      if (i < n - 3) {
        limit = Math.floor((out[i] + out[i + 1] + out[i + 2] + out[i + 3] + 2) / 4);
      } else if (i < n) {
        limit = out[i];
      }
    }
    if (i < n) {
      stride++;
      if (out[i] !== limit) sum += out[i];
      else sum += limit;
    }
  }
  return out;
}

function buildRleHeader(llLens, hlit, dLens, hdist, useRleZeros, useRleSame, emit) {
  const total = hlit + hdist;
  let rleLen = 0;
  clFreqBuf.fill(0);
  let extraBitsTotal = 0;

  let i = 0;
  while (i < total) {
    const v = i < hlit ? llLens[i] : dLens[i - hlit];
    let run = 1;
    while (i + run < total) {
      const nv = (i + run) < hlit ? llLens[i + run] : dLens[i + run - hlit];
      if (nv !== v) break;
      run++;
    }
    i += run;

    if (v === 0 && useRleZeros) {
      while (run >= 11) {
        const rep = run > 138 ? 138 : run;
        if (emit) { rleSymBuf[rleLen] = 18; rleExtBuf[rleLen] = rep - 11; }
        rleLen++;
        clFreqBuf[18]++;
        extraBitsTotal += 7;
        run -= rep;
      }
      if (run >= 3) {
        if (emit) { rleSymBuf[rleLen] = 17; rleExtBuf[rleLen] = run - 3; }
        rleLen++;
        clFreqBuf[17]++;
        extraBitsTotal += 3;
        run = 0;
      }
      while (run > 0) {
        if (emit) { rleSymBuf[rleLen] = 0; rleExtBuf[rleLen] = 0; }
        rleLen++;
        clFreqBuf[0]++;
        run--;
      }
    } else if (v > 0 && useRleSame && run >= 4) {
      if (emit) { rleSymBuf[rleLen] = v; rleExtBuf[rleLen] = 0; }
      rleLen++;
      clFreqBuf[v]++;
      run--;
      while (run >= 3) {
        const rep = run > 6 ? 6 : run;
        if (emit) { rleSymBuf[rleLen] = 16; rleExtBuf[rleLen] = rep - 3; }
        rleLen++;
        clFreqBuf[16]++;
        extraBitsTotal += 2;
        run -= rep;
      }
      while (run > 0) {
        if (emit) { rleSymBuf[rleLen] = v; rleExtBuf[rleLen] = 0; }
        rleLen++;
        clFreqBuf[v]++;
        run--;
      }
    } else {
      while (run > 0) {
        if (emit) { rleSymBuf[rleLen] = v; rleExtBuf[rleLen] = 0; }
        rleLen++;
        clFreqBuf[v]++;
        run--;
      }
    }
  }

  computeBitLengths(clFreqBuf, 19, 7, clLensBuf);

  let hclen = 19;
  while (hclen > 4 && clLensBuf[CL_ORDER[hclen - 1]] === 0) hclen--;

  let bits = 17 + 3 * hclen + extraBitsTotal;
  for (let s = 0; s < 19; s++) {
    if (clFreqBuf[s] > 0) bits += clFreqBuf[s] * clLensBuf[s];
  }

  if (!emit) return bits;
  return {
    bits,
    hclen,
    clLens: clLensBuf.slice(),
    rleSyms: rleSymBuf.slice(0, rleLen),
    rleExts: rleExtBuf.slice(0, rleLen),
  };
}

// Fast exact single-mode dynamic block evaluator for block splitting search (8x faster, zero GC).
function evalDynamicBlockFast(llFreq, dFreq) {
  let hlit = 286;
  while (hlit > 257 && llFreq[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && dFreq[hdist - 1] === 0) hdist--;

  const origEob = llFreq[256];
  if (origEob === 0) llFreq[256] = 1;

  computeBitLengths(llFreq, hlit, 15, evalLlLensCand);
  computeBitLengths(dFreq, hdist, 15, evalDLensCand);

  let dUsed = false;
  for (let s = 0; s < hdist; s++) if (evalDLensCand[s] > 0) { dUsed = true; break; }
  if (!dUsed) evalDLensCand[0] = 1;

  let dataBits = 0;
  for (let s = 0; s < hlit; s++) {
    const f = llFreq[s];
    if (f > 0) dataBits += f * evalLlLensCand[s];
  }
  for (let s = 0; s < hdist; s++) {
    const f = dFreq[s];
    if (f > 0) dataBits += f * evalDLensCand[s];
  }

  const hBits = buildRleHeader(evalLlLensCand, hlit, evalDLensCand, hdist, true, true, false);
  llFreq[256] = origEob;
  return dataBits + hBits;
}

// Full dynamic block evaluator trying raw + RLE-smoothed frequencies x 4 RLE header modes.
function evalDynamicBlock(llFreq, dFreq, wantDetails) {
  let hlit = 286;
  while (hlit > 257 && llFreq[hlit - 1] === 0) hlit--;

  let hdist = 30;
  while (hdist > 1 && dFreq[hdist - 1] === 0) hdist--;

  const origEob = llFreq[256];
  if (origEob === 0) llFreq[256] = 1;

  let bestBits = Infinity;
  let bestLlLens = null;
  let bestDLens = null;
  let bestMode = 0;

  const numCombos = wantDetails ? 4 : 2;
  for (let combo = 0; combo < numCombos; combo++) {
    const rleLL = (combo & 1) !== 0;
    const rleD = wantDetails ? (combo & 2) !== 0 : rleLL;
    const useLL = rleLL ? optimizeCountsForRle(llFreq, hlit, rleOptLLBuf) : llFreq;
    const useD = rleD ? optimizeCountsForRle(dFreq, hdist, rleOptDBuf) : dFreq;
    if (rleLL && useLL[256] === 0) useLL[256] = 1;

    computeBitLengths(useLL, hlit, 15, evalLlLensCand);
    computeBitLengths(useD, hdist, 15, evalDLensCand);

    if (rleLL || rleD) {
      let valid = true;
      for (let s = 0; s < hlit; s++) if (llFreq[s] > 0 && evalLlLensCand[s] === 0) { valid = false; break; }
      if (valid) for (let s = 0; s < hdist; s++) if (dFreq[s] > 0 && evalDLensCand[s] === 0) { valid = false; break; }
      if (!valid) continue;
    }

    let dUsed = false;
    for (let s = 0; s < hdist; s++) if (evalDLensCand[s] > 0) { dUsed = true; break; }
    if (!dUsed) evalDLensCand[0] = 1;

    let dataBits = 0;
    for (let s = 0; s < hlit; s++) {
      const f = llFreq[s];
      if (f > 0) dataBits += f * evalLlLensCand[s];
    }
    for (let s = 0; s < hdist; s++) {
      const f = dFreq[s];
      if (f > 0) dataBits += f * evalDLensCand[s];
    }

    for (let mode = 0; mode < 4; mode++) {
      const hBits = buildRleHeader(evalLlLensCand, hlit, evalDLensCand, hdist, (mode & 1) !== 0, (mode & 2) !== 0, false);
      const total = dataBits + hBits;
      if (total < bestBits) {
        bestBits = total;
        bestMode = mode;
        if (wantDetails) {
          bestLlLens = evalLlLensCand.slice(0, hlit);
          bestDLens = evalDLensCand.slice(0, hdist);
        }
      }
    }
  }

  llFreq[256] = origEob;

  if (!wantDetails) return bestBits;
  const header = buildRleHeader(bestLlLens, hlit, bestDLens, hdist, (bestMode & 1) !== 0, (bestMode & 2) !== 0, true);
  return {
    bits: bestBits,
    hlit,
    hdist,
    llLens: bestLlLens,
    dLens: bestDLens,
    header,
  };
}

function evalFixedBlockDataBits(llFreq, dFreq) {
  let bits = 3;
  for (let s = 0; s < 286; s++) {
    const f = llFreq[s];
    if (f > 0) bits += f * FIXED_LL_LENS[s];
  }
  if (llFreq[256] === 0) bits += FIXED_LL_LENS[256];
  for (let s = 0; s < 30; s++) {
    const f = dFreq[s];
    if (f > 0) bits += f * 5;
  }
  return bits;
}

function computeSameFull(data) {
  const n = data.length;
  const same = new Uint16Array(n);
  if (n === 0) return same;
  same[n - 1] = 1;
  for (let i = n - 2; i >= 0; i--) {
    if (data[i] === data[i + 1]) {
      const v = same[i + 1] + 1;
      same[i] = v > 259 ? 259 : v;
    } else {
      same[i] = 1;
    }
  }
  return same;
}

function computeSamePeriodic(data, period) {
  const n = data.length;
  const sp = new Uint16Array(n);
  if (period !== 3 && period !== 4) return sp;
  for (let i = n - 1; i >= 0; i--) {
    if (i + period < n && data[i] === data[i + period]) {
      const v = sp[i + period] + period;
      sp[i] = v > 259 ? 259 : v;
    } else {
      sp[i] = period;
    }
  }
  return sp;
}

// Helper: insert position p (with !isRun) into BT3 without emitting matches.
function bt3InsertOnly(data, p, endLim, maxDepth) {
  const maxL = endLim - p < 258 ? endLim - p : 258;
  if (maxL < 3) return;
  const h = Math.imul((data[p] << 16) | (data[p + 1] << 8) | data[p + 2], 2654435761) >>> 16;
  let cur = gBtHead[h];
  gBtHead[h] = p;
  const winLimit = p > WIN_SIZE ? p - WIN_SIZE : 0;
  let ptr0 = ((p & BT_WIN_MASK) << 1) + 1;
  let ptr1 = (p & BT_WIN_MASK) << 1;
  let len0 = 0;
  let len1 = 0;
  for (let depth = 0; depth < maxDepth; depth++) {
    if (cur < winLimit) {
      gBtSon[ptr0] = -1;
      gBtSon[ptr1] = -1;
      return;
    }
    const curSlot = (cur & BT_WIN_MASK) << 1;
    let l = len0 < len1 ? len0 : len1;
    while (l < maxL && data[cur + l] === data[p + l]) l++;
    if (l === maxL) {
      gBtSon[ptr1] = gBtSon[curSlot];
      gBtSon[ptr0] = gBtSon[curSlot + 1];
      return;
    }
    if (data[cur + l] < data[p + l]) {
      gBtSon[ptr1] = cur;
      ptr1 = curSlot + 1;
      cur = gBtSon[ptr1];
      len1 = l;
    } else {
      gBtSon[ptr0] = cur;
      ptr0 = curSlot;
      cur = gBtSon[ptr0];
      len0 = l;
    }
  }
  gBtSon[ptr0] = -1;
  gBtSon[ptr1] = -1;
}

// Fast initial lazy/greedy LZ77 parse (RB-BT3 for structured images, fast hash-chain for noisy photos maxDepth <= 12).
function fastLz77Full(data, same, sameP, rowSize, bpp, maxDepth) {
  const n = data.length;
  const hasPer = bpp === 3 || bpp === 4;
  const useHash = maxDepth <= 12;
  if (useHash) { gHead1.fill(-1); gPrev1.fill(-1); }
  else gBtHead.fill(-1);
  gHead2.fill(-1);
  gPrev2.fill(-1);
  gLastRunPos.fill(-1);

  let cap = Math.max(4096, n >>> 1);
  let syms = new Uint16Array(cap);
  let dists = new Uint16Array(cap);
  let bytePos = new Int32Array(cap);
  let count = 0;

  const pushSym = (s, d, pos) => {
    if (count === cap) {
      cap <<= 1;
      const ns = new Uint16Array(cap); ns.set(syms); syms = ns;
      const nd = new Uint16Array(cap); nd.set(dists); dists = nd;
      const nb = new Int32Array(cap); nb.set(bytePos); bytePos = nb;
    }
    syms[count] = s;
    dists[count] = d;
    bytePos[count] = pos;
    count++;
  };

  const insertRun = (p) => {
    if (p + 2 >= n) return;
    const b0 = data[p];
    const s = same[p];
    if (s >= 3) {
      const sCap = s > 258 ? 258 : s;
      const nextB = p + sCap < n ? data[p + sCap] : 0;
      const h2 = ((b0 << 10) ^ (sCap << 5) ^ nextB) & HASH_MASK;
      gPrev2[p & WIN_MASK] = gHead2[h2];
      gHead2[h2] = p;
      gLastRunPos[b0] = p;
    } else if (hasPer) {
      const sCap = sameP[p] > 258 ? 258 : sameP[p];
      const nextB = p + sCap < n ? data[p + sCap] : 0;
      const h2 = (Math.imul((b0 << 16) | (data[p + 1] << 8) | nextB, 2654435761) ^ (sCap * 40503)) & HASH_MASK;
      gPrev2[p & WIN_MASK] = gHead2[h2];
      gHead2[h2] = p;
      const ph = ((b0 << 4) ^ (data[p + 1] << 2) ^ data[p + 2]) & 4095;
      gLastPixPos[ph] = p;
    }
  };
  if (hasPer) gLastPixPos.fill(-1);

  let fbLen = 0;
  let fbDist = 0;

  const findAndInsert = (p, depthLim) => {
    const maxL = n - p < 258 ? n - p : 258;
    if (maxL < 3) { fbLen = 0; fbDist = 0; return; }
    const b0 = data[p];
    const s = same[p];
    const sp = hasPer ? sameP[p] : 0;
    const winLimit = p > WIN_SIZE ? p - WIN_SIZE : 0;
    let bestLen = 2;
    let bestDist = 0;

    if (p > 0 && data[p - 1] === b0 && s >= 3) {
      bestLen = s < maxL ? s : maxL;
      bestDist = 1;
      if (bestLen >= 258) { fbLen = 258; fbDist = 1; return; }
    }

    if (s < 3) {
      for (let pd = 3; pd <= 4; pd++) {
        if (p >= pd && p - pd >= winLimit && data[p - pd] === b0 && data[p - pd + 1] === data[p + 1] && data[p - pd + 2] === data[p + 2]) {
          let l = 3;
          while (l < maxL && data[p - pd + l] === data[p + l]) l++;
          if (l > bestLen) { bestLen = l; bestDist = pd; }
        }
      }
    }

    if (s < 3 && (useHash || sp < 12)) {
      if (useHash) {
        const b1 = data[p + 1], b2 = data[p + 2];
        const h = ((b0 << 10) ^ (b1 << 5) ^ b2) & HASH_MASK;
        let cp = gHead1[h], steps = 0;
        while (cp >= winLimit && steps < depthLim) {
          if (data[cp + bestLen] === data[p + bestLen] && data[cp] === b0 && data[cp + 1] === b1 && data[cp + 2] === b2) {
            let l = 3;
            while (l < maxL && data[cp + l] === data[p + l]) l++;
            if (l > bestLen) { bestLen = l; bestDist = p - cp; if (l >= maxL) break; }
          }
          const nxt = gPrev1[cp & WIN_MASK];
          if (nxt >= cp) break;
          cp = nxt;
          steps++;
        }
        gPrev1[p & WIN_MASK] = gHead1[h];
        gHead1[h] = p;
      } else {
        const h = Math.imul((b0 << 16) | (data[p + 1] << 8) | data[p + 2], 2654435761) >>> 16;
        let cur = gBtHead[h];
        gBtHead[h] = p;
        let ptr0 = ((p & BT_WIN_MASK) << 1) + 1;
        let ptr1 = (p & BT_WIN_MASK) << 1;
        let len0 = 0, len1 = 0;
        let closed = false;
        for (let depth = 0; depth < depthLim; depth++) {
          if (cur < winLimit) break;
          const curSlot = (cur & BT_WIN_MASK) << 1;
          let l = len0 < len1 ? len0 : len1;
          while (l < maxL && data[cur + l] === data[p + l]) l++;
          if (l > bestLen) { bestLen = l; bestDist = p - cur; }
          if (l === maxL) {
            gBtSon[ptr1] = gBtSon[curSlot];
            gBtSon[ptr0] = gBtSon[curSlot + 1];
            closed = true;
            break;
          }
          if (data[cur + l] < data[p + l]) {
            gBtSon[ptr1] = cur;
            ptr1 = curSlot + 1;
            cur = gBtSon[ptr1];
            len1 = l;
          } else {
            gBtSon[ptr0] = cur;
            ptr0 = curSlot;
            cur = gBtSon[ptr0];
            len0 = l;
          }
        }
        if (!closed) { gBtSon[ptr0] = -1; gBtSon[ptr1] = -1; }
      }
    } else if (s >= 3) {
      if (bestDist === 0) {
        const lr = gLastRunPos[b0];
        if (lr >= winLimit) {
          let l = s < maxL ? s : maxL;
          const sr = same[lr];
          if (sr < l) l = sr;
          if (l > bestLen) { bestLen = l; bestDist = p - lr; }
        }
      }
      if (bestLen < maxL) {
        const sCap = s > 258 ? 258 : s;
        const nextB = p + sCap < n ? data[p + sCap] : 0;
        const h2 = ((b0 << 10) ^ (sCap << 5) ^ nextB) & HASH_MASK;
        let cp = gHead2[h2], steps = 0;
        while (cp >= winLimit && steps < depthLim) {
          if (data[cp + bestLen] === data[p + bestLen] && same[cp] >= sCap && data[cp] === b0) {
            let l = sCap;
            while (l < maxL && data[cp + l] === data[p + l]) l++;
            if (l > bestLen) { bestLen = l; bestDist = p - cp; if (l >= maxL) break; }
          }
          const nxt = gPrev2[cp & WIN_MASK];
          if (nxt >= cp) break;
          cp = nxt;
          steps++;
        }
      }
      insertRun(p);
    } else {
      const b1 = data[p + 1], b2 = data[p + 2];
      if (bestLen < maxL) {
        const ph = ((b0 << 4) ^ (b1 << 2) ^ b2) & 4095;
        const lp = gLastPixPos[ph];
        if (lp >= winLimit && data[lp] === b0 && data[lp + 1] === b1 && data[lp + 2] === b2) {
          let l = 3;
          while (l < maxL && data[lp + l] === data[p + l]) l++;
          if (l > bestLen) { bestLen = l; bestDist = p - lp; }
        }
      }
      if (bestLen < maxL) {
        const sCap = sp > 258 ? 258 : sp;
        const nextB = p + sCap < n ? data[p + sCap] : 0;
        const h2 = (Math.imul((b0 << 16) | (b1 << 8) | nextB, 2654435761) ^ (sCap * 40503)) & HASH_MASK;
        let cp = gHead2[h2], steps = 0;
        while (cp >= winLimit && steps < depthLim) {
          if (data[cp + bestLen] === data[p + bestLen] && data[cp] === b0 && data[cp + 1] === b1 && data[cp + 2] === b2) {
            let l = 3;
            while (l < maxL && data[cp + l] === data[p + l]) l++;
            if (l > bestLen) { bestLen = l; bestDist = p - cp; if (l >= maxL) break; }
          }
          const nxt = gPrev2[cp & WIN_MASK];
          if (nxt >= cp) break;
          cp = nxt;
          steps++;
        }
      }
      insertRun(p);
    }

    if (rowSize > 4 && bestLen < maxL) {
      const b1 = data[p + 1], b2 = data[p + 2];
      const maxK = rowSize < 2500 ? 4 : 6;
      for (let k = 1, rd = rowSize; k <= maxK && rd <= WIN_SIZE && rd <= p; k++, rd += rowSize) {
        const cp = p - rd;
        if (data[cp + bestLen] === data[p + bestLen] && data[cp] === b0 && data[cp + 1] === b1 && data[cp + 2] === b2) {
          let l = 3;
          while (l < maxL && data[cp + l] === data[p + l]) l++;
          if (l > bestLen) { bestLen = l; bestDist = rd; if (l >= maxL) break; }
        }
      }
    }

    fbLen = bestDist > 0 ? bestLen : 0;
    fbDist = bestDist;
  };

  let p = 0;
  let haveNext = false;
  let nextLen = 0, nextDist = 0;

  while (p < n) {
    let len1, dist1;
    if (haveNext) {
      len1 = nextLen; dist1 = nextDist; haveNext = false;
    } else {
      findAndInsert(p, maxDepth);
      len1 = fbLen; dist1 = fbDist;
    }

    if (len1 >= 3 && (len1 > 3 || dist1 <= 4096)) {
      if (len1 < 32 && p + 1 < n) {
        findAndInsert(p + 1, maxDepth);
        if (fbLen > len1 + 1 || (fbLen === len1 + 1 && fbDist < dist1)) {
          pushSym(data[p], 0, p);
          haveNext = true;
          nextLen = fbLen;
          nextDist = fbDist;
          p++;
          continue;
        }
        pushSym(256 + len1, dist1, p);
        const endP = p + len1;
        const insSkip = (q) => {
          if (q + 2 >= n) return;
          if (same[q] < 3 && (useHash || !hasPer || sameP[q] < 12)) {
            if (useHash) {
              const h = ((data[q] << 10) ^ (data[q + 1] << 5) ^ data[q + 2]) & HASH_MASK;
              gPrev1[q & WIN_MASK] = gHead1[h]; gHead1[h] = q;
            } else bt3InsertOnly(data, q, n, 8);
          } else if (same[q] < 258 || q === endP - 1) insertRun(q);
        };
        if (len1 < 48) { for (let q = p + 2; q < endP; q++) insSkip(q); }
        else insSkip(endP - 1);
        p = endP;
        continue;
      }
      pushSym(256 + len1, dist1, p);
      const endP = p + len1;
      const insSkip = (q) => {
        if (q + 2 >= n) return;
        if (same[q] < 3 && (useHash || !hasPer || sameP[q] < 12)) {
          if (useHash) {
            const h = ((data[q] << 10) ^ (data[q + 1] << 5) ^ data[q + 2]) & HASH_MASK;
            gPrev1[q & WIN_MASK] = gHead1[h]; gHead1[h] = q;
          } else bt3InsertOnly(data, q, n, 8);
        } else if (same[q] < 258 || q === endP - 1) insertRun(q);
      };
      if (len1 < 48) { for (let q = p + 1; q < endP; q++) insSkip(q); }
      else insSkip(endP - 1);
      p = endP;
    } else {
      pushSym(data[p], 0, p);
      p++;
    }
  }

  return {
    syms: syms.subarray(0, count),
    dists: dists.subarray(0, count),
    bytePos: bytePos.subarray(0, count),
    count,
  };
}

// Checkpointed Dynamic Block Splitter with Global 1D DP over micro-atoms (solves A-B-A regime sandwiches!)
// plus exact 9-point local boundary snapping and recursive sub-splitting.
function splitSymbolStream(syms, dists, M, maxBlocks, minSegLen, maxCp, fineScan) {
  const symCode = new Uint16Array(M);
  const distCode = new Uint8Array(M);
  const extraPrefix = new Int32Array(M + 1);
  for (let i = 0; i < M; i++) {
    const s = syms[i];
    if (s < 256) {
      symCode[i] = s;
      distCode[i] = 255;
      extraPrefix[i + 1] = extraPrefix[i];
    } else {
      const len = s - 256;
      const ds = distSym(dists[i]);
      symCode[i] = LEN_TO_SYM[len];
      distCode[i] = ds;
      extraPrefix[i + 1] = extraPrefix[i] + LEN_TO_EXTRA[len] + DIST_EXTRA_BITS[ds];
    }
  }

  const STEP = Math.max(128, Math.ceil(M / maxCp));
  const numCp = Math.floor(M / STEP) + 1;
  const STRIDE = 316;
  const cp = new Int32Array(numCp * STRIDE);
  const curFreq = new Int32Array(STRIDE);
  for (let i = 0; i < M; i++) {
    curFreq[symCode[i]]++;
    const dc = distCode[i];
    if (dc !== 255) curFreq[286 + dc]++;
    if ((i + 1) % STEP === 0) cp.set(curFreq, (((i + 1) / STEP) | 0) * STRIDE);
  }

  const tmpLL = new Int32Array(286);
  const tmpD = new Int32Array(30);
  const fillFreq = (l, r, llOut, dOut) => {
    const cL = Math.floor(l / STEP);
    const cR = Math.floor(r / STEP);
    const offL = cL * STRIDE;
    const offR = cR * STRIDE;
    for (let s = 0; s < 286; s++) llOut[s] = cp[offR + s] - cp[offL + s];
    for (let s = 0; s < 30; s++) dOut[s] = cp[offR + 286 + s] - cp[offL + 286 + s];
    for (let i = cL * STEP; i < l; i++) {
      llOut[symCode[i]]--;
      const dc = distCode[i];
      if (dc !== 255) dOut[dc]--;
    }
    for (let i = cR * STEP; i < r; i++) {
      llOut[symCode[i]]++;
      const dc = distCode[i];
      if (dc !== 255) dOut[dc]++;
    }
    llOut[256] = 1;
  };

  const rangeCost = (l, r) => {
    if (r <= l) return 0;
    fillFreq(l, r, tmpLL, tmpD);
    const extra = extraPrefix[r] - extraPrefix[l];
    const dyn = evalDynamicBlockFast(tmpLL, tmpD) + extra;
    const fix = evalFixedBlockDataBits(tmpLL, tmpD) + extra;
    return dyn < fix ? dyn : fix;
  };

  const findBest = (l, r) => {
    const NUM = 9;
    let lo = l + 1;
    let hi = r - 1;
    if (hi - lo < 128) return { pos: -1, cost: Infinity };
    let bestPos = -1;
    let bestCost = Infinity;
    const pts = new Int32Array(NUM);
    let lastVal = Infinity;
    for (let iter = 0; iter < 7 && hi - lo >= NUM; iter++) {
      const span = hi - lo;
      for (let k = 0; k < NUM; k++) pts[k] = lo + Math.floor(((k + 1) * span) / (NUM + 1));
      let bestK = 0, minV = Infinity;
      for (let k = 0; k < NUM; k++) {
        const v = rangeCost(l, pts[k]) + rangeCost(pts[k], r);
        if (v < minV) { minV = v; bestK = k; }
      }
      if (minV < bestCost) { bestCost = minV; bestPos = pts[bestK]; }
      if (minV >= lastVal) break;
      lastVal = minV;
      lo = bestK === 0 ? lo : pts[bestK - 1];
      hi = bestK === NUM - 1 ? hi : pts[bestK + 1];
    }
    if (fineScan && hi - lo > 0 && hi - lo < 16) {
      for (let p = lo; p <= hi; p += 2) {
        const v = rangeCost(l, p) + rangeCost(p, r);
        if (v < bestCost) { bestCost = v; bestPos = p; }
      }
    }
    return { pos: bestPos, cost: bestCost };
  };

  // Phase 1: Global 1D DP over K <= 28 exact-aligned micro-atoms (catches A-B-A regime sandwiches!).
  let segs = null;
  const K = Math.min(28, Math.floor(M / Math.max(256, minSegLen >>> 1)));
  if (fineScan && K >= 3 && maxBlocks >= 4) {
    const atomPos = new Int32Array(K + 1);
    for (let k = 0; k <= K; k++) atomPos[k] = Math.floor((k * M) / K);
    const atomCp = new Int32Array((K + 1) * STRIDE);
    for (let k = 1; k <= K; k++) {
      fillFreq(0, atomPos[k], tmpLL, tmpD);
      const off = k * STRIDE;
      for (let s = 0; s < 286; s++) atomCp[off + s] = tmpLL[s];
      atomCp[off + 256] = 0;
      for (let s = 0; s < 30; s++) atomCp[off + 286 + s] = tmpD[s];
    }
    const atomRangeCost = (a, b) => {
      const oL = a * STRIDE, oR = b * STRIDE;
      for (let s = 0; s < 286; s++) tmpLL[s] = atomCp[oR + s] - atomCp[oL + s];
      for (let s = 0; s < 30; s++) tmpD[s] = atomCp[oR + 286 + s] - atomCp[oL + 286 + s];
      tmpLL[256] = 1;
      const extra = extraPrefix[atomPos[b]] - extraPrefix[atomPos[a]];
      const dyn = evalDynamicBlockFast(tmpLL, tmpD) + extra;
      const fix = evalFixedBlockDataBits(tmpLL, tmpD) + extra;
      return dyn < fix ? dyn : fix;
    };

    const dp = new Float64Array(K + 1).fill(1e30);
    const prevAtom = new Int32Array(K + 1).fill(-1);
    dp[0] = 0;
    for (let j = 1; j <= K; j++) {
      for (let i = 0; i < j; i++) {
        const c = dp[i] + atomRangeCost(i, j) + (i > 0 ? 16 : 0);
        if (c < dp[j]) { dp[j] = c; prevAtom[j] = i; }
      }
    }

    const cuts = [];
    for (let cur = K; cur > 0; cur = prevAtom[cur]) cuts.push(atomPos[cur]);
    cuts.push(0);
    cuts.reverse();

    // Locally snap each DP boundary to exact symbol precision inside [cuts[t-1], cuts[t+1]].
    for (let pass = 0; pass < 2 && cuts.length > 2; pass++) {
      for (let t = 1; t < cuts.length - 1; t++) {
        const left = cuts[t - 1], right = cuts[t + 1];
        const atomW = Math.max(256, Math.ceil(M / K));
        const lo = Math.max(left + 128, cuts[t] - atomW);
        const hi = Math.min(right - 128, cuts[t] + atomW);
        if (hi <= lo) continue;
        let bestP = cuts[t], bestV = rangeCost(left, bestP) + rangeCost(bestP, right);
        const NUM = 9;
        let sLo = lo, sHi = hi;
        const pts = new Int32Array(NUM);
        for (let iter = 0; iter < 5 && sHi - sLo >= NUM; iter++) {
          const span = sHi - sLo;
          for (let k = 0; k < NUM; k++) pts[k] = sLo + Math.floor(((k + 1) * span) / (NUM + 1));
          let bestK = 0, minV = Infinity;
          for (let k = 0; k < NUM; k++) {
            const v = rangeCost(left, pts[k]) + rangeCost(pts[k], right);
            if (v < minV) { minV = v; bestK = k; }
          }
          if (minV < bestV) { bestV = minV; bestP = pts[bestK]; }
          sLo = bestK === 0 ? sLo : pts[bestK - 1];
          sHi = bestK === NUM - 1 ? sHi : pts[bestK + 1];
        }
        cuts[t] = bestP;
      }
    }

    segs = [];
    for (let t = 0; t + 1 < cuts.length; t++) {
      segs.push({ l: cuts[t], r: cuts[t + 1], cost: rangeCost(cuts[t], cuts[t + 1]), done: false });
    }
  } else {
    segs = [{ l: 0, r: M, cost: rangeCost(0, M), done: false }];
  }

  // Phase 2: Recursive greedy refinement on any remaining large segment up to maxBlocks.
  while (segs.length < maxBlocks) {
    let pick = -1, maxLen = 0;
    for (let i = 0; i < segs.length; i++) {
      if (!segs[i].done && segs[i].r - segs[i].l > maxLen) {
        maxLen = segs[i].r - segs[i].l;
        pick = i;
      }
    }
    if (pick < 0 || maxLen < minSegLen) break;
    const seg = segs[pick];
    const res = findBest(seg.l, seg.r);
    if (res.pos > seg.l && res.pos < seg.r && res.cost + 16 < seg.cost) {
      segs.splice(
        pick,
        1,
        { l: seg.l, r: res.pos, cost: rangeCost(seg.l, res.pos), done: false },
        { l: res.pos, r: seg.r, cost: rangeCost(res.pos, seg.r), done: false },
      );
    } else {
      seg.done = true;
    }
  }
  return { segs, fillFreq, extraPrefix };
}

function splitBlocks(data, same, sameP, rowSize, bpp, maxBlocks, fastChain) {
  const n = data.length;
  if (maxBlocks <= 1 || n < 8192) return { boundaries: [0, n], initFreqs: [null] };
  const lz = fastLz77Full(data, same, sameP, rowSize, bpp, Math.min(20, Math.max(12, fastChain)));
  if (lz.count < 1024) return { boundaries: [0, n], initFreqs: [null] };

  const { segs, fillFreq, extraPrefix } = splitSymbolStream(lz.syms, lz.dists, lz.count, maxBlocks, 384, 2000, true);
  const boundaries = [0];
  const initFreqs = [];
  for (let i = 0; i < segs.length; i++) {
    const seg = segs[i];
    if (i > 0) {
      const bp = lz.bytePos[seg.l];
      if (bp <= boundaries[boundaries.length - 1] || bp >= n) continue;
      boundaries.push(bp);
    }
    const ll = new Int32Array(286);
    const dd = new Int32Array(30);
    fillFreq(seg.l, seg.r, ll, dd);
    initFreqs.push({ ll, dd, extra: extraPrefix[seg.r] - extraPrefix[seg.l] });
  }
  boundaries.push(n);
  return { boundaries, initFreqs };
}

function refineSplitOptimizedBlock(block, maxSubBlocks) {
  const M = block.count;
  if (maxSubBlocks <= 1 || M < 768) return [block];
  const { segs, fillFreq, extraPrefix } = splitSymbolStream(block.syms, block.dists, M, maxSubBlocks, 384, 768, false);
  if (segs.length === 1) return [block];

  const byteOff = new Int32Array(M + 1);
  byteOff[0] = block.start;
  for (let i = 0; i < M; i++) byteOff[i + 1] = byteOff[i] + (block.syms[i] < 256 ? 1 : block.syms[i] - 256);

  return segs.map((seg) => {
    const llFreq = new Int32Array(286);
    const dFreq = new Int32Array(30);
    fillFreq(seg.l, seg.r, llFreq, dFreq);
    const extra = extraPrefix[seg.r] - extraPrefix[seg.l];
    const dyn = evalDynamicBlock(llFreq, dFreq, false) + extra;
    const fix = evalFixedBlockDataBits(llFreq, dFreq) + extra;
    return {
      start: byteOff[seg.l],
      end: byteOff[seg.r],
      syms: block.syms.subarray(seg.l, seg.r),
      dists: block.dists.subarray(seg.l, seg.r),
      count: seg.r - seg.l,
      llFreq,
      dFreq,
      bits: dyn < fix ? dyn : fix,
    };
  });
}

// Compute exact Pareto-optimal match list for every position in block [blockStart, blockEnd)
// using Period-aware Run-Bucket BT3 (carries tree state continuously across sequential blocks!).
function computeBlockMatches(data, same, sameP, rowSize, bpp, blockStart, blockEnd, maxDepth, resetState = true) {
  const B = blockEnd - blockStart;
  const winStart = blockStart > WIN_SIZE ? blockStart - WIN_SIZE : 0;
  const hasPer = bpp === 3 || bpp === 4;
  const useHash = maxDepth <= 28;

  const insertRun = (p) => {
    if (p + 2 >= data.length) return;
    const b0 = data[p];
    const s = same[p];
    if (s >= 3) {
      const sCap = s > 258 ? 258 : s;
      const nextB = p + sCap < data.length ? data[p + sCap] : 0;
      const h2 = ((b0 << 10) ^ (sCap << 5) ^ nextB) & HASH_MASK;
      gPrev2[p & WIN_MASK] = gHead2[h2];
      gHead2[h2] = p;
      gLastRunPos[b0] = p;
    } else if (hasPer && !useHash) {
      const sp = sameP[p];
      const sCap = sp > 258 ? 258 : sp;
      const nextB = p + sCap < data.length ? data[p + sCap] : 0;
      const h2 = (Math.imul((b0 << 16) | (data[p + 1] << 8) | nextB, 2654435761) ^ (sCap * 40503)) & HASH_MASK;
      gPrev2[p & WIN_MASK] = gHead2[h2];
      gHead2[h2] = p;
      const ph = ((b0 << 4) ^ (data[p + 1] << 2) ^ data[p + 2]) & 4095;
      gLastPixPos[ph] = p;
    }
  };

  if (resetState) {
    if (useHash) { gHead1.fill(-1); gPrev1.fill(-1); }
    else gBtHead.fill(-1);
    gHead2.fill(-1);
    gPrev2.fill(-1);
    gLastRunPos.fill(-1);
    if (hasPer && !useHash) gLastPixPos.fill(-1);
    for (let p = winStart; p < blockStart; p++) {
      const s = same[p];
      const sp = hasPer ? sameP[p] : 0;
      if (s < 3 && (useHash || sp < 12)) {
        if (useHash) {
          if (p + 2 < data.length) {
            const h = ((data[p] << 10) ^ (data[p + 1] << 5) ^ data[p + 2]) & HASH_MASK;
            gPrev1[p & WIN_MASK] = gHead1[h]; gHead1[h] = p;
          }
        } else bt3InsertOnly(data, p, data.length, 16);
      } else if (s < 258 || p === blockStart - 1 || data[p] !== data[p + 1]) {
        insertRun(p);
      }
    }
  } else if (blockStart >= 2) {
    for (let p = blockStart - 2; p < blockStart; p++) {
      const s = same[p];
      const sp = hasPer ? sameP[p] : 0;
      if (s < 3 && (useHash || sp < 12)) {
        if (useHash) {
          if (p + 2 < data.length) {
            const h = ((data[p] << 10) ^ (data[p + 1] << 5) ^ data[p + 2]) & HASH_MASK;
            gPrev1[p & WIN_MASK] = gHead1[h]; gHead1[h] = p;
          }
        } else bt3InsertOnly(data, p, data.length, 16);
      } else insertRun(p);
    }
  }

  const mOff = new Int32Array(B + 1);
  let poolCap = Math.max(8192, B * 2);
  let mLen = new Uint16Array(poolCap);
  let mDist = new Uint16Array(poolCap);
  let poolSize = 0;

  const ensurePool = (need) => {
    if (poolSize + need > poolCap) {
      poolCap = Math.max(poolCap * 2, poolSize + need + 4096);
      const nl = new Uint16Array(poolCap); nl.set(mLen); mLen = nl;
      const nd = new Uint16Array(poolCap); nd.set(mDist); mDist = nd;
    }
  };

  let prev258Dist = 0;

  for (let i = 0; i < B; i++) {
    const startP = poolSize;
    mOff[i] = startP;
    const p = blockStart + i;
    const maxL = blockEnd - p < 258 ? blockEnd - p : 258;
    if (maxL < 3) { prev258Dist = 0; continue; }

    const b0 = data[p];
    const s = same[p];
    const sp = hasPer ? sameP[p] : 0;

    // Fast path 1: interior of a >=258 uniform run -> (258, 1) strictly dominates everything.
    if (s >= 258 && p > 0 && data[p - 1] === b0) {
      ensurePool(1);
      mLen[poolSize] = 258;
      mDist[poolSize] = 1;
      poolSize++;
      prev258Dist = 1;
      continue;
    }

    // Fast path 2: O(1) extension of previous position's 258-byte match!
    let known258Dist = 0;
    if (prev258Dist > 1 && maxL === 258 && p >= prev258Dist && data[p + 257] === data[p - prev258Dist + 257]) {
      if (prev258Dist <= 4) {
        ensurePool(1);
        mLen[poolSize] = 258;
        mDist[poolSize] = prev258Dist;
        poolSize++;
        if (s < 3 && sp < 12 && (i & 7) === 0) bt3InsertOnly(data, p, blockEnd, 8);
        continue;
      }
      known258Dist = prev258Dist;
    }

    prev258Dist = 0;
    let bestLen = 2;
    let bestDist = 0;
    const winLimit = p > WIN_SIZE ? p - WIN_SIZE : 0;

    if (p > 0 && data[p - 1] === b0 && s >= 3) {
      const rl = s < maxL ? s : maxL;
      ensurePool(1);
      mLen[poolSize] = rl;
      mDist[poolSize] = 1;
      poolSize++;
      bestLen = rl;
      bestDist = 1;
    }

    // Fast O(1) check for period-3 and period-4 solid pixel runs (RGB/RGBA filter 0).
    if (bestLen < maxL && s < 3) {
      for (let pd = 3; pd <= 4; pd++) {
        if (p >= pd && p - pd >= winLimit && data[p - pd] === b0 && data[p - pd + 1] === data[p + 1] && data[p - pd + 2] === data[p + 2]) {
          let l = 3;
          while (l < maxL && data[p - pd + l] === data[p + l]) l++;
          if (l > bestLen) {
            ensurePool(1);
            mLen[poolSize] = l;
            mDist[poolSize] = pd;
            poolSize++;
            bestLen = l;
            bestDist = pd;
            if (l >= maxL) break;
          }
        }
      }
    }

    const isPerRun = !useHash && s < 3 && sp >= 12;
    if (s < 3 && !isPerRun) {
      if (useHash) {
        // Ultra-fast hash-chain with 1-byte bestLen quick-reject for noisy full-screen photo images!
        const b1 = data[p + 1], b2 = data[p + 2];
        const h = ((b0 << 10) ^ (b1 << 5) ^ b2) & HASH_MASK;
        const hLim = known258Dist > 0 ? Math.max(winLimit, p - known258Dist + 1) : winLimit;
        let cp = gHead1[h], steps = 0;
        const cLim = known258Dist > 0 ? 8 : maxDepth;
        while (cp >= hLim && steps < cLim) {
          if (data[cp + bestLen] === data[p + bestLen] && data[cp] === b0 && data[cp + 1] === b1 && data[cp + 2] === b2) {
            let l = 3;
            while (l < maxL && data[cp + l] === data[p + l]) l++;
            if (l > bestLen) {
              ensurePool(1);
              mLen[poolSize] = l;
              mDist[poolSize] = p - cp;
              poolSize++;
              bestLen = l;
              bestDist = p - cp;
              if (l >= maxL) break;
            }
          }
          const nxt = gPrev1[cp & WIN_MASK];
          if (nxt >= cp) break;
          cp = nxt;
          steps++;
        }
        gPrev1[p & WIN_MASK] = gHead1[h];
        gHead1[h] = p;
      } else {
        // Pure non-run positions go into BT3 -> compare up to treeMaxL (data.length) to keep BST exact across blocks!
        const treeMaxL = data.length - p < 258 ? data.length - p : 258;
        const depthLim = bestLen >= 258
          ? 4
          : known258Dist > 0
            ? (maxDepth > 8 ? 8 : maxDepth)
            : (bestLen >= 192 ? 12 : bestLen >= 128 ? 24 : maxDepth);
        const h = Math.imul((b0 << 16) | (data[p + 1] << 8) | data[p + 2], 2654435761) >>> 16;
        let cur = gBtHead[h];
        gBtHead[h] = p;
        let ptr0 = ((p & BT_WIN_MASK) << 1) + 1;
        let ptr1 = (p & BT_WIN_MASK) << 1;
        let len0 = 0;
        let len1 = 0;
        let closed = false;
        for (let depth = 0; depth < depthLim; depth++) {
          if (cur < winLimit) break;
          const curSlot = (cur & BT_WIN_MASK) << 1;
          let l = len0 < len1 ? len0 : len1;
          while (l < treeMaxL && data[cur + l] === data[p + l]) l++;
          const emitL = l < maxL ? l : maxL;
          if (emitL > bestLen && (known258Dist === 0 || (p - cur) < known258Dist)) {
            ensurePool(1);
            mLen[poolSize] = emitL;
            mDist[poolSize] = p - cur;
            poolSize++;
            bestLen = emitL;
            bestDist = p - cur;
          }
          if (l === treeMaxL) {
            gBtSon[ptr1] = gBtSon[curSlot];
            gBtSon[ptr0] = gBtSon[curSlot + 1];
            closed = true;
            break;
          }
          if (data[cur + l] < data[p + l]) {
            gBtSon[ptr1] = cur;
            ptr1 = curSlot + 1;
            cur = gBtSon[ptr1];
            len1 = l;
          } else {
            gBtSon[ptr0] = cur;
            ptr0 = curSlot;
            cur = gBtSon[ptr0];
            len0 = l;
          }
        }
        if (!closed) { gBtSon[ptr0] = -1; gBtSon[ptr1] = -1; }
      }
    } else if (s >= 3) {
      // Period-1 Run-Bucket search
      const runLimit = known258Dist > 0 ? Math.max(winLimit, p - known258Dist + 1) : winLimit;
      let chainLim = known258Dist > 0 ? (maxDepth > 8 ? 8 : maxDepth) : maxDepth;
      if (bestLen >= 192 && chainLim > 12) chainLim = 12;
      else if (bestLen >= 128 && chainLim > 24) chainLim = 24;

      if (bestLen === 2) {
        const lr = gLastRunPos[b0];
        if (lr >= runLimit) {
          let l = s < maxL ? s : maxL;
          const sr = same[lr];
          if (sr < l) l = sr;
          if (l > bestLen) {
            ensurePool(1);
            mLen[poolSize] = l;
            mDist[poolSize] = p - lr;
            poolSize++;
            bestLen = l;
            bestDist = p - lr;
          }
        }
      }
      if (bestLen < maxL) {
        const sCap = s > 258 ? 258 : s;
        const nextB = p + sCap < blockEnd ? data[p + sCap] : 0;
        const h2 = ((b0 << 10) ^ (sCap << 5) ^ nextB) & HASH_MASK;
        let cp = gHead2[h2];
        let steps = 0;
        while (cp >= runLimit && steps < chainLim) {
          if (data[cp + bestLen] === data[p + bestLen] && same[cp] >= sCap && data[cp] === b0) {
            let l = sCap;
            while (l < maxL && data[cp + l] === data[p + l]) l++;
            if (l > bestLen) {
              ensurePool(1);
              mLen[poolSize] = l;
              mDist[poolSize] = p - cp;
              poolSize++;
              bestLen = l;
              bestDist = p - cp;
              if (l >= maxL) break;
              if (l >= 192 && chainLim > 12) chainLim = 12;
              else if (l >= 128 && chainLim > 24) chainLim = 24;
            }
          }
          const nxt = gPrev2[cp & WIN_MASK];
          if (nxt >= cp) break;
          cp = nxt;
          steps++;
        }
      }
      insertRun(p);
    } else {
      // Period-bpp Run-Bucket search (prevents solid RGB/RGBA spans from creating degenerate BT3 spines!)
      const runLimit = known258Dist > 0 ? Math.max(winLimit, p - known258Dist + 1) : winLimit;
      const b1 = data[p + 1], b2 = data[p + 2];
      if (bestLen < maxL) {
        const ph = ((b0 << 4) ^ (b1 << 2) ^ b2) & 4095;
        const lp = gLastPixPos[ph];
        if (lp >= runLimit && data[lp] === b0 && data[lp + 1] === b1 && data[lp + 2] === b2) {
          let l = 3;
          while (l < maxL && data[lp + l] === data[p + l]) l++;
          if (l > bestLen) {
            ensurePool(1);
            mLen[poolSize] = l;
            mDist[poolSize] = p - lp;
            poolSize++;
            bestLen = l;
            bestDist = p - lp;
          }
        }
      }
      if (bestLen < maxL) {
        const sCap = sp > 258 ? 258 : sp;
        const nextB = p + sCap < blockEnd ? data[p + sCap] : 0;
        const h2 = (Math.imul((b0 << 16) | (b1 << 8) | nextB, 2654435761) ^ (sCap * 40503)) & HASH_MASK;
        let cp = gHead2[h2];
        let steps = 0;
        const chainLim = known258Dist > 0 ? 8 : Math.min(maxDepth, 48);
        while (cp >= runLimit && steps < chainLim) {
          if (data[cp + bestLen] === data[p + bestLen] && data[cp] === b0 && data[cp + 1] === b1 && data[cp + 2] === b2) {
            let l = 3;
            while (l < maxL && data[cp + l] === data[p + l]) l++;
            if (l > bestLen) {
              ensurePool(1);
              mLen[poolSize] = l;
              mDist[poolSize] = p - cp;
              poolSize++;
              bestLen = l;
              bestDist = p - cp;
              if (l >= maxL) break;
            }
          }
          const nxt = gPrev2[cp & WIN_MASK];
          if (nxt >= cp) break;
          cp = nxt;
          steps++;
        }
      }
      insertRun(p);
    }

    // Explicit Pareto-exact vertical cross-row check (skip on shallow noisy-photo mode maxDepth <= 28)
    if (rowSize > 4 && maxDepth > 28 && bestLen < maxL) {
      const b1 = data[p + 1], b2 = data[p + 2];
      const maxK = rowSize < 2500 ? 4 : 6;
      for (let k = 1, rd = rowSize; k <= maxK && rd <= WIN_SIZE && rd <= p; k++, rd += rowSize) {
        if (known258Dist > 0 && rd >= known258Dist) break;
        const cp = p - rd;
        if (data[cp + bestLen] === data[p + bestLen] && data[cp] === b0 && data[cp + 1] === b1 && data[cp + 2] === b2) {
          let l = 3;
          while (l < maxL && data[cp + l] === data[p + l]) l++;
          if (l > bestLen) {
            while (poolSize > startP && mDist[poolSize - 1] >= rd && mLen[poolSize - 1] <= l) poolSize--;
            ensurePool(1);
            mLen[poolSize] = l;
            mDist[poolSize] = rd;
            poolSize++;
            bestLen = l;
            bestDist = rd;
            if (l >= maxL) break;
          }
        }
      }
    }

    if (known258Dist > 0 && bestLen < 258) {
      ensurePool(1);
      mLen[poolSize] = 258;
      mDist[poolSize] = known258Dist;
      poolSize++;
      bestLen = 258;
      bestDist = known258Dist;
    }

    if (bestLen === 258) prev258Dist = bestDist;
  }
  mOff[B] = poolSize;

  const mDistSym = new Uint8Array(poolSize);
  for (let k = 0; k < poolSize; k++) mDistSym[k] = distSym(mDist[k]);

  return {
    mOff,
    mLen: mLen.subarray(0, poolSize),
    mDist: mDist.subarray(0, poolSize),
    mDistSym,
  };
}

// Dual-Basin Iterative Viterbi Optimal Parsing on a single block [blockStart, blockEnd)
// with Exact-258 polish iteration and zero extra match-finding cost!
function optimizeBlock(data, same, sameP, rowSize, bpp, blockStart, blockEnd, maxDepth, numIters, initFreq, preMatches = null, preBase = 0, allowExact258 = true, resetState = true) {
  const B = blockEnd - blockStart;
  const matches = preMatches ?? computeBlockMatches(data, same, sameP, rowSize, bpp, blockStart, blockEnd, maxDepth, resetState);
  const { mOff, mLen, mDist, mDistSym } = matches;
  const baseShift = preMatches ? (blockStart - preBase) : 0;

  const dpCost = new Float64Array(B + 1);
  const pathLen = new Uint16Array(B + 1);
  const pathDist = new Uint16Array(B + 1);

  const litCost = new Float64Array(256);
  const lenCost = new Float64Array(259);
  const distSymCost = new Float64Array(30);

  const llFreq = new Int32Array(286);
  const dFreq = new Int32Array(30);
  const prevLLFreq = new Float64Array(286);
  const prevDFreq = new Float64Array(30);
  const bestLLFreq = new Int32Array(286);
  const bestDFreq = new Int32Array(30);

  const btSyms = new Uint16Array(B);
  const btDists = new Uint16Array(B);

  const litOnlyFreq = new Int32Array(286);
  for (let i = 0; i < B; i++) litOnlyFreq[data[blockStart + i]]++;
  litOnlyFreq[256] = 1;
  const zeroDFreq = new Int32Array(30);
  const allLitDyn = evalDynamicBlock(litOnlyFreq, zeroDFreq, false);
  const allLitFix = evalFixedBlockDataBits(litOnlyFreq, zeroDFreq);
  const allLitBits = allLitDyn < allLitFix ? allLitDyn : allLitFix;

  let primaryLitStart = !initFreq;
  let gBitsPerByte = 0.0;
  if (initFreq) {
    const gDyn = evalDynamicBlockFast(initFreq.ll, initFreq.dd) + (initFreq.extra || 0);
    gBitsPerByte = gDyn / Math.max(1, B);
    if (allLitBits <= gDyn * 1.12) primaryLitStart = true;
  }

  let bestTotalBits = allLitBits;
  let bestSyms = null;
  let bestDists = null;
  let bestCount = B;
  bestLLFreq.set(litOnlyFreq);
  bestDFreq.fill(0);
  let bestIsPureLit = true;

  const initModel = (useLit, dampOverride) => {
    if (useLit) {
      const logB = Math.log2(Math.max(2, B + 1));
      for (let s = 0; s < 256; s++) {
        const f = litOnlyFreq[s];
        litCost[s] = f > 0 ? Math.min(15, logB - Math.log2(f)) : Math.min(18, logB + 1.0);
      }
      for (let l = 3; l <= 258; l++) lenCost[l] = 12.0 + LEN_TO_EXTRA[l];
      for (let s = 0; s < 30; s++) distSymCost[s] = 4.5 + DIST_EXTRA_BITS[s];
    } else {
      const shortDamp = dampOverride >= 0 ? dampOverride : (gBitsPerByte > 0.60 ? 0.0 : gBitsPerByte > 0.30 ? 0.25 : 1.0);
      let llSum = 0;
      for (let s = 0; s < 286; s++) llSum += (s >= 257 && s <= 259) ? initFreq.ll[s] * shortDamp : initFreq.ll[s];
      let dSum = 0;
      for (let s = 0; s < 30; s++) dSum += initFreq.dd[s];
      const logLL = Math.log2(Math.max(2, llSum));
      const logD = Math.log2(Math.max(2, dSum));
      const missLL = Math.min(18, logLL + 1.0);
      const missD = Math.min(18, logD + 1.0);
      for (let s = 0; s < 256; s++) {
        const f = initFreq.ll[s];
        litCost[s] = f > 0 ? Math.min(15, logLL - Math.log2(f)) : missLL;
      }
      for (let l = 3; l <= 258; l++) {
        const sym = LEN_TO_SYM[l];
        const f = (sym >= 257 && sym <= 259) ? initFreq.ll[sym] * shortDamp : initFreq.ll[sym];
        lenCost[l] = (f > 0 ? Math.min(15, logLL - Math.log2(f)) : missLL) + LEN_TO_EXTRA[l];
      }
      for (let s = 0; s < 30; s++) {
        const f = initFreq.dd[s];
        distSymCost[s] = (f > 0 ? Math.min(15, logD - Math.log2(f)) : missD) + DIST_EXTRA_BITS[s];
      }
    }
  };

  const compact = data.length <= 1200000;
  const canExact258 = allowExact258 && !preMatches && compact && B <= 350000;
  const runBasin = (basinIdx, basinIters, useLit, dampOverride) => {
    initModel(useLit, dampOverride);
    let rngState = (0x9e3779b9 ^ (B * 2654435761) ^ blockStart ^ (basinIdx * 0x85ebca6b)) >>> 0;
    if (rngState === 0) rngState = 1;
    const nextRand = () => {
      rngState ^= rngState << 13;
      rngState ^= rngState >>> 17;
      rngState ^= rngState << 5;
      return rngState >>> 0;
    };

    const basinBestLL = new Int32Array(286);
    const basinBestD = new Int32Array(30);
    let basinBestBits = Infinity;
    let lastExactBits = Infinity;
    let noImproveCount = 0;
    let stallCount = 0;
    let didExactPolish = false;

    for (let iter = 0; iter < basinIters; iter++) {
      dpCost.fill(1e30);
      dpCost[0] = 0;
      const isFinalPolish = basinIdx === 0 && canExact258 && !didExactPolish
        && (iter === basinIters - 1 || (noImproveCount === 2 && iter >= 4));
      if (isFinalPolish) didExactPolish = true;
      const isPhoto = maxDepth <= 28;
      const lowSpan = isPhoto ? 2 : compact ? 6 : 4;
      const hiSpan = isPhoto ? 2 : compact ? 4 : 3;
      const fullLim = isFinalPolish ? 258 : isPhoto ? 10 : compact ? 24 : 16;

      for (let i = 0; i < B; i++) {
        const baseC = dpCost[i];
        if (baseC >= 1e29) continue;

        const mi = baseShift + i;
        const startM = mOff[mi];
        const endM = mOff[mi + 1];

        if (endM === startM + 1 && mLen[startM] === 258 && mDist[startM] <= 4 && i + 258 <= B && i > 0) {
          const pS = mOff[mi - 1], nS = mOff[mi + 1], nE = mOff[mi + 2];
          if (startM === pS + 1 && mLen[pS] === 258 && mDist[pS] <= 4 && nE === nS + 1 && mLen[nS] === 258 && mDist[nS] <= 4) {
            const c258 = baseC + lenCost[258] + distSymCost[mDistSym[startM]];
            if (c258 < dpCost[i + 258]) { dpCost[i + 258] = c258; pathLen[i + 258] = 258; pathDist[i + 258] = mDist[startM]; }
            continue;
          }
        }

        const cLit = baseC + litCost[data[blockStart + i]];
        if (cLit < dpCost[i + 1]) { dpCost[i + 1] = cLit; pathLen[i + 1] = 1; pathDist[i + 1] = 0; }

        // Skip interior of any sustained 258-byte single-Pareto match (even for compact images!)
        if (endM === startM + 1 && mLen[startM] === 258 && i + 258 <= B && i > 0) {
          const pS = mOff[mi - 1], nS = mOff[mi + 1], nE = mOff[mi + 2];
          if (startM === pS + 1 && mLen[pS] === 258 && mDist[pS] === mDist[startM]
              && nE === nS + 1 && mLen[nS] === 258 && mDist[nS] === mDist[startM]) {
            const c258 = baseC + lenCost[258] + distSymCost[mDistSym[startM]];
            if (c258 < dpCost[i + 258]) { dpCost[i + 258] = c258; pathLen[i + 258] = 258; pathDist[i + 258] = mDist[startM]; }
            continue;
          }
        }

        let prevL = 2;
        for (let k = startM; k < endM; k++) {
          const ml = mLen[k], md = mDist[k], dc = baseC + distSymCost[mDistSym[k]];
          const maxL = i + ml <= B ? ml : B - i;
          // Inside Exact-258 polish, avoid O(258) inner loop on interior 258-byte matches!
          const effLim = (isFinalPolish && maxL === 258 && i > 0 && i + 258 < B
            && mOff[mi] > mOff[mi - 1] && mLen[mOff[mi] - 1] === 258 && mDist[mOff[mi] - 1] === md
            && mOff[mi + 2] > mOff[mi + 1] && mLen[mOff[mi + 2] - 1] === 258 && mDist[mOff[mi + 2] - 1] === md)
            ? 24 : fullLim;
          if (maxL <= effLim || maxL - prevL <= lowSpan + hiSpan) {
            for (let l = prevL + 1; l <= maxL; l++) {
              const c = dc + lenCost[l];
              if (c < dpCost[i + l]) { dpCost[i + l] = c; pathLen[i + l] = l; pathDist[i + l] = md; }
            }
          } else {
            const lowEnd = prevL + lowSpan < maxL ? prevL + lowSpan : maxL;
            for (let l = prevL + 1; l <= lowEnd; l++) {
              const c = dc + lenCost[l];
              if (c < dpCost[i + l]) { dpCost[i + l] = c; pathLen[i + l] = l; pathDist[i + l] = md; }
            }
            const hiStart = maxL - hiSpan > lowEnd ? maxL - hiSpan : lowEnd + 1;
            for (let bIdx = 0; bIdx < 8; bIdx++) {
              const bl = LEN_BREAKPOINTS[bIdx];
              if (bl >= hiStart) break;
              if (bl > lowEnd) {
                const c = dc + lenCost[bl];
                if (c < dpCost[i + bl]) { dpCost[i + bl] = c; pathLen[i + bl] = bl; pathDist[i + bl] = md; }
              }
            }
            for (let l = hiStart; l <= maxL; l++) {
              const c = dc + lenCost[l];
              if (c < dpCost[i + l]) { dpCost[i + l] = c; pathLen[i + l] = l; pathDist[i + l] = md; }
            }
          }
          prevL = ml;
        }
      }

      let count = 0;
      let pos = B;
      while (pos > 0) {
        const l = pathLen[pos];
        const d = pathDist[pos];
        btSyms[count] = d === 0 ? data[blockStart + pos - 1] : 256 + l;
        btDists[count] = d;
        count++;
        pos -= l;
      }

      llFreq.fill(0);
      dFreq.fill(0);
      llFreq[256] = 1;
      let extraBits = 0;

      for (let k = 0, r = count - 1; k < r; k++, r--) {
        const ts = btSyms[k]; btSyms[k] = btSyms[r]; btSyms[r] = ts;
        const td = btDists[k]; btDists[k] = btDists[r]; btDists[r] = td;
      }
      for (let k = 0; k < count; k++) {
        const s = btSyms[k];
        if (s < 256) {
          llFreq[s]++;
        } else {
          const len = s - 256;
          const ds = distSym(btDists[k]);
          llFreq[LEN_TO_SYM[len]]++;
          dFreq[ds]++;
          extraBits += LEN_TO_EXTRA[len] + DIST_EXTRA_BITS[ds];
        }
      }

      const dynBits = (compact || iter >= basinIters - 2 ? evalDynamicBlock(llFreq, dFreq, false) : evalDynamicBlockFast(llFreq, dFreq)) + extraBits;
      const fixBits = evalFixedBlockDataBits(llFreq, dFreq) + extraBits;
      const exactBits = dynBits < fixBits ? dynBits : fixBits;

      if (exactBits < basinBestBits) {
        basinBestBits = exactBits;
        basinBestLL.set(llFreq);
        basinBestD.set(dFreq);
        noImproveCount = 0;
      } else {
        noImproveCount++;
      }

      if (exactBits < bestTotalBits) {
        bestTotalBits = exactBits;
        bestSyms = btSyms.slice(0, count);
        bestDists = btDists.slice(0, count);
        bestCount = count;
        bestLLFreq.set(llFreq);
        bestDFreq.set(dFreq);
        bestIsPureLit = false;
      }

      if (iter === basinIters - 1) break;
      if (noImproveCount >= 3 && iter >= 4) break;

      const improvedThisIter = exactBits < lastExactBits;
      if (!improvedThisIter) stallCount++;
      else stallCount = 0;
      lastExactBits = exactBits;

      const blend = (iter <= 3 || improvedThisIter) ? 1.0 : 0.5;
      let llSum = 0;
      let dSum = 0;
      for (let s = 0; s < 286; s++) {
        const cur = llFreq[s];
        let f = (iter === 0 || cur === 0) ? cur : (1 - blend) * prevLLFreq[s] + blend * cur;
        if (stallCount >= 2 && iter >= 4 && f > 0 && (nextRand() & 15) === 0) {
          const alt = basinBestLL[nextRand() % 286];
          f = alt > 0 ? (alt * 0.5 + f * 0.5) : f * 0.85;
        }
        prevLLFreq[s] = f;
        llSum += f;
      }
      for (let s = 0; s < 30; s++) {
        const cur = dFreq[s];
        let f = (iter === 0 || cur === 0) ? cur : (1 - blend) * prevDFreq[s] + blend * cur;
        if (stallCount >= 2 && iter >= 4 && f > 0 && (nextRand() & 15) === 0) {
          const alt = basinBestD[nextRand() % 30];
          f = alt > 0 ? (alt * 0.5 + f * 0.5) : f * 0.85;
        }
        prevDFreq[s] = f;
        dSum += f;
      }

      if ((iter >= basinIters - 2 || noImproveCount === 2) && basinIters >= 4) {
        const exactLL = computeBitLengths(basinBestLL, 286, 15);
        const exactD = computeBitLengths(basinBestD, 30, 15);
        const invLL = Math.min(18, Math.log2(Math.max(2, llSum)) + 1.0);
        const invD = Math.min(18, Math.log2(Math.max(2, dSum)) + 1.0);
        for (let s = 0; s < 256; s++) litCost[s] = exactLL[s] > 0 ? exactLL[s] : invLL;
        for (let l = 3; l <= 258; l++) {
          const sym = LEN_TO_SYM[l];
          lenCost[l] = (exactLL[sym] > 0 ? exactLL[sym] : invLL) + LEN_TO_EXTRA[l];
        }
        for (let s = 0; s < 30; s++) distSymCost[s] = (exactD[s] > 0 ? exactD[s] : invD) + DIST_EXTRA_BITS[s];
      } else {
        const logLL = Math.log2(Math.max(2, llSum));
        const logD = Math.log2(Math.max(2, dSum));
        const missLL = Math.min(18, logLL + 1.0);
        const missD = Math.min(18, logD + 1.0);
        for (let s = 0; s < 256; s++) {
          const f = prevLLFreq[s];
          litCost[s] = f > 0 ? Math.min(15, logLL - Math.log2(f)) : missLL;
        }
        for (let l = 3; l <= 258; l++) {
          const sym = LEN_TO_SYM[l];
          const f = prevLLFreq[sym];
          lenCost[l] = (f > 0 ? Math.min(15, logLL - Math.log2(f)) : missLL) + LEN_TO_EXTRA[l];
        }
        for (let s = 0; s < 30; s++) {
          const f = prevDFreq[s];
          distSymCost[s] = (f > 0 ? Math.min(15, logD - Math.log2(f)) : missD) + DIST_EXTRA_BITS[s];
        }
      }
    }
  };

  // Basin 1: primary empirical / literal warm-start
  runBasin(0, numIters, primaryLitStart, -1);

  // Basin 2: opposite warm-start on same precomputed BT3 match pool (targets compact & crossover blocks)
  if (!preMatches && B >= 8192 && numIters >= 6 && allowExact258 && (bestTotalBits / B) > 0.30
      && (compact || (B <= 180000 && gBitsPerByte >= 0.35 && gBitsPerByte <= 1.25))) {
    const altIters = Math.min(numIters, 4);
    if (primaryLitStart && initFreq) {
      runBasin(1, altIters, false, 0.25);
    } else if (!primaryLitStart) {
      runBasin(1, altIters, true, -1);
    }
  }

  if (bestIsPureLit) {
    bestSyms = new Uint16Array(B);
    for (let i = 0; i < B; i++) bestSyms[i] = data[blockStart + i];
    bestDists = new Uint16Array(B);
  }

  return {
    start: blockStart,
    end: blockEnd,
    syms: bestSyms,
    dists: bestDists,
    count: bestCount,
    llFreq: bestLLFreq,
    dFreq: bestDFreq,
    bits: bestTotalBits,
    matches: preMatches ? null : matches,
  };
}

class BitWriter {
  constructor(initialCap) {
    this.buf = new Uint8Array(initialCap);
    this.bytePos = 0;
    this.bitBuf = 0;
    this.bitCount = 0;
  }

  ensure(extraBytes) {
    if (this.bytePos + extraBytes > this.buf.length) {
      const next = new Uint8Array(Math.max(this.buf.length * 2, this.bytePos + extraBytes + 4096));
      next.set(this.buf);
      this.buf = next;
    }
  }

  writeBits(val, n) {
    this.bitBuf |= val << this.bitCount;
    this.bitCount += n;
    while (this.bitCount >= 8) {
      if (this.bytePos >= this.buf.length) this.ensure(4096);
      this.buf[this.bytePos++] = this.bitBuf & 0xff;
      this.bitBuf >>>= 8;
      this.bitCount -= 8;
    }
  }

  alignByte() {
    if (this.bitCount > 0) {
      if (this.bytePos >= this.buf.length) this.ensure(4096);
      this.buf[this.bytePos++] = this.bitBuf & 0xff;
      this.bitBuf = 0;
      this.bitCount = 0;
    }
  }

  writeBytes(arr, start, end) {
    const len = end - start;
    this.ensure(len);
    this.buf.set(arr.subarray(start, end), this.bytePos);
    this.bytePos += len;
  }

  writeUint16LE(v) {
    this.ensure(2);
    this.buf[this.bytePos++] = v & 0xff;
    this.buf[this.bytePos++] = (v >>> 8) & 0xff;
  }

  writeUint32BE(v) {
    this.ensure(4);
    this.buf[this.bytePos++] = (v >>> 24) & 0xff;
    this.buf[this.bytePos++] = (v >>> 16) & 0xff;
    this.buf[this.bytePos++] = (v >>> 8) & 0xff;
    this.buf[this.bytePos++] = v & 0xff;
  }

  finish() {
    return this.buf.subarray(0, this.bytePos);
  }
}

function emitBlockSyms(bw, syms, dists, count, llCodes, llLens, dCodes, dLens) {
  for (let k = 0; k < count; k++) {
    const s = syms[k];
    if (s < 256) {
      bw.writeBits(llCodes[s], llLens[s]);
    } else {
      const len = s - 256, lSym = LEN_TO_SYM[len], lExt = LEN_TO_EXTRA[len];
      bw.writeBits(llCodes[lSym], llLens[lSym]);
      if (lExt > 0) bw.writeBits(LEN_TO_EXTRA_VAL[len], lExt);
      const dist = dists[k], dSym = distSym(dist), dExt = DIST_EXTRA_BITS[dSym];
      bw.writeBits(dCodes[dSym], dLens[dSym]);
      if (dExt > 0) bw.writeBits(dist - DIST_BASE[dSym], dExt);
    }
  }
  bw.writeBits(llCodes[256], llLens[256]);
}

function writeBlock(bw, data, block, isFinal) {
  const rawLen = block.end - block.start;
  const padBits = (8 - ((bw.bitCount + 3) & 7)) & 7;
  const numStoredSub = Math.max(1, Math.ceil(rawLen / 65535));
  const storedBits = numStoredSub === 1
    ? 3 + padBits + 32 + rawLen * 8
    : 3 + padBits + numStoredSub * 40 - 8 + rawLen * 8;

  let extraBits = 0;
  const { syms, dists, count } = block;
  for (let k = 0; k < count; k++) {
    const s = syms[k];
    if (s >= 256) extraBits += LEN_TO_EXTRA[s - 256] + DIST_EXTRA_BITS[distSym(dists[k])];
  }

  const dyn = evalDynamicBlock(block.llFreq, block.dFreq, true);
  const dynTotal = dyn.bits + extraBits;
  const fixTotal = evalFixedBlockDataBits(block.llFreq, block.dFreq) + extraBits;

  if (storedBits <= dynTotal && storedBits <= fixTotal) {
    let off = block.start, rem = rawLen;
    while (true) {
      const chunk = rem > 65535 ? 65535 : rem;
      bw.writeBits((rem - chunk === 0 && isFinal) ? 1 : 0, 1);
      bw.writeBits(0, 2);
      bw.alignByte();
      bw.writeUint16LE(chunk);
      bw.writeUint16LE((~chunk) & 0xffff);
      if (chunk > 0) bw.writeBytes(data, off, off + chunk);
      off += chunk;
      rem -= chunk;
      if (rem === 0) break;
    }
    return;
  }

  if (fixTotal <= dynTotal) {
    bw.writeBits(isFinal ? 1 : 0, 1);
    bw.writeBits(1, 2);
    emitBlockSyms(bw, syms, dists, count, FIXED_LL_CODES, FIXED_LL_LENS, FIXED_D_CODES, FIXED_D_LENS);
    return;
  }

  const llCodes = buildCanonicalCodes(dyn.llLens, dyn.hlit);
  const dCodes = buildCanonicalCodes(dyn.dLens, dyn.hdist);
  const { hclen, clLens, rleSyms, rleExts } = dyn.header;
  const clCodes = buildCanonicalCodes(clLens, 19);

  bw.writeBits(isFinal ? 1 : 0, 1);
  bw.writeBits(2, 2);
  bw.writeBits(dyn.hlit - 257, 5);
  bw.writeBits(dyn.hdist - 1, 5);
  bw.writeBits(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) bw.writeBits(clLens[CL_ORDER[i]], 3);
  for (let i = 0; i < rleSyms.length; i++) {
    const rs = rleSyms[i];
    bw.writeBits(clCodes[rs], clLens[rs]);
    if (rs === 16) bw.writeBits(rleExts[i], 2);
    else if (rs === 17) bw.writeBits(rleExts[i], 3);
    else if (rs === 18) bw.writeBits(rleExts[i], 7);
  }
  emitBlockSyms(bw, syms, dists, count, llCodes, dyn.llLens, dCodes, dyn.dLens);
}

function tryMergeAdjacentBlocks(blocks) {
  let i = 0;
  while (i + 1 < blocks.length) {
    const a = blocks[i];
    const b = blocks[i + 1];
    const mLL = new Int32Array(286);
    const mD = new Int32Array(30);
    for (let s = 0; s < 286; s++) mLL[s] = a.llFreq[s] + b.llFreq[s];
    mLL[256] = 1;
    for (let s = 0; s < 30; s++) mD[s] = a.dFreq[s] + b.dFreq[s];

    let aExtra = 0;
    for (let k = 0; k < a.count; k++) if (a.syms[k] >= 256) aExtra += LEN_TO_EXTRA[a.syms[k] - 256] + DIST_EXTRA_BITS[distSym(a.dists[k])];
    let bExtra = 0;
    for (let k = 0; k < b.count; k++) if (b.syms[k] >= 256) bExtra += LEN_TO_EXTRA[b.syms[k] - 256] + DIST_EXTRA_BITS[distSym(b.dists[k])];

    const mergedDyn = evalDynamicBlock(mLL, mD, false) + aExtra + bExtra;
    const mergedFix = evalFixedBlockDataBits(mLL, mD) + aExtra + bExtra;
    const mergedBits = mergedDyn < mergedFix ? mergedDyn : mergedFix;

    if (mergedBits <= a.bits + b.bits) {
      const syms = new Uint16Array(a.count + b.count);
      syms.set(a.syms, 0);
      syms.set(b.syms, a.count);
      const dists = new Uint16Array(a.count + b.count);
      dists.set(a.dists, 0);
      dists.set(b.dists, a.count);
      blocks.splice(i, 2, {
        start: a.start,
        end: b.end,
        syms,
        dists,
        count: a.count + b.count,
        llFreq: mLL,
        dFreq: mD,
        bits: mergedBits,
      });
    } else {
      i++;
    }
  }
}

export function optimalDeflateZlib(data, opts = {}) {
  const numIters = opts.numIters ?? 8;
  const maxChain = opts.maxChain ?? 64;
  const maxBlocks = opts.maxBlocks ?? 32;
  const fastChain = opts.fastChain ?? Math.min(maxChain, 24);
  const allowReOpt = opts.allowReOpt !== false;
  const rowSize = opts.rowSize ?? 0;
  const bpp = opts.bpp ?? 0;

  const same = computeSameFull(data);
  const sameP = computeSamePeriodic(data, bpp);
  const splitRes = (maxBlocks <= 1 || data.length < 8192)
    ? { boundaries: [0, data.length], initFreqs: [null] }
    : splitBlocks(data, same, sameP, rowSize, bpp, maxBlocks, fastChain);
  const boundaries = splitRes.boundaries;
  const initFreqs = splitRes.initFreqs;

  const blocks = [];
  for (let i = 0; i < boundaries.length - 1; i++) {
    const blk = optimizeBlock(data, same, sameP, rowSize, bpp, boundaries[i], boundaries[i + 1], maxChain, numIters, initFreqs[i] || null, null, 0, allowReOpt, i === 0);
    const subBlocks = refineSplitOptimizedBlock(blk, 4);
    if (subBlocks.length > 1) {
      let subSum = 0;
      for (let j = 0; j < subBlocks.length; j++) subSum += subBlocks[j].bits;
      const doReOpt = allowReOpt && subSum + 64 < blk.bits;
      for (let j = 0; j < subBlocks.length; j++) {
        const sb = subBlocks[j];
        if (doReOpt) {
          const reOpt = optimizeBlock(data, same, sameP, rowSize, bpp, sb.start, sb.end, maxChain, 3, { ll: sb.llFreq, dd: sb.dFreq, extra: 0 }, blk.matches, blk.start, false, false);
          blocks.push(reOpt.bits < sb.bits ? reOpt : sb);
        } else {
          blocks.push(sb);
        }
      }
    } else {
      blocks.push(blk);
    }
    blk.matches = null;
  }
  if (blocks.length > 1) tryMergeAdjacentBlocks(blocks);

  const bw = new BitWriter(Math.max(4096, (data.length >>> 2) + 1024));
  bw.buf[bw.bytePos++] = 0x78;
  bw.buf[bw.bytePos++] = 0xda;

  for (let i = 0; i < blocks.length; i++) {
    writeBlock(bw, data, blocks[i], i === blocks.length - 1);
  }
  bw.alignByte();
  bw.writeUint32BE(adler32(data, 0, data.length));
  return bw.finish();
}
