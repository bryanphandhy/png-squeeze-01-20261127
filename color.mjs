// Lossless PNG color-type reduction (bit depth 8: types 0, 2, 3, 4, 6) + co-occurrence TSP/MinLA palette ordering.
// Preserves all 4 RGBA channels identically (including RGB of alpha=0 pixels).

const LOG2_DIST = new Float64Array(257);
for (let d = 0; d <= 256; d++) LOG2_DIST[d] = Math.log2(1 + d);

function analyzeRgba(rgba) {
  const n = rgba.length >>> 2;
  let allOpaque = true;
  let allGrey = true;
  let trnsValid = true;
  let trnsRgb = -1;
  const map = new Map();
  let tooMany = false;

  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const r = rgba[d];
    const g = rgba[d + 1];
    const b = rgba[d + 2];
    const a = rgba[d + 3];
    if (a !== 255) {
      allOpaque = false;
      if (trnsValid) {
        if (a !== 0) {
          trnsValid = false;
        } else {
          const rgb = (r << 16) | (g << 8) | b;
          if (trnsRgb === -1) trnsRgb = rgb;
          else if (trnsRgb !== rgb) trnsValid = false;
        }
      }
    }
    if (r !== g || r !== b) allGrey = false;
    if (!tooMany) {
      const key = ((a << 24) | (b << 16) | (g << 8) | r) >>> 0;
      const prev = map.get(key);
      if (prev === undefined) {
        if (map.size === 256) {
          tooMany = true;
        } else {
          map.set(key, 1);
        }
      } else {
        map.set(key, prev + 1);
      }
    }
  }

  let trnsKey = null;
  if (!allOpaque && trnsValid && trnsRgb !== -1) {
    // Verify no opaque pixel shares trnsRgb (exact RGB preservation for all pixels).
    let clash = false;
    const kr = (trnsRgb >>> 16) & 255;
    const kg = (trnsRgb >>> 8) & 255;
    const kb = trnsRgb & 255;
    for (let d = 0; d < rgba.length; d += 4) {
      if (rgba[d + 3] === 255 && rgba[d] === kr && rgba[d + 1] === kg && rgba[d + 2] === kb) {
        clash = true;
        break;
      }
    }
    if (!clash) trnsKey = allGrey ? kr : trnsRgb;
  }

  let colours = null;
  if (!tooMany) {
    colours = [];
    for (const [key, count] of map.entries()) {
      colours.push({
        key,
        r: key & 255,
        g: (key >>> 8) & 255,
        b: (key >>> 16) & 255,
        a: (key >>> 24) & 255,
        count,
      });
    }
    // Canonical deterministic base order before any optimization.
    colours.sort((x, y) => x.key - y.key);
  }

  return { allOpaque, allGrey, trnsKey, colours };
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  if (ct === 0) {
    for (let i = 0, d = 0; i < n; i++, d += 4) out[i] = rgba[d];
  } else if (ct === 4) {
    for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += 2) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    }
  } else {
    for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += 3) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

// Compute horizontal + vertical adjacent-pixel co-occurrence matrix on canonical index image.
function computeCooccurrence(baseIdx, width, height, k) {
  const wh = new Float64Array(k * k);
  const wv = new Float64Array(k * k);
  for (let y = 0; y < height; y++) {
    const row = y * width;
    for (let x = 1; x < width; x++) {
      const a = baseIdx[row + x - 1];
      const b = baseIdx[row + x];
      if (a !== b) {
        wh[a * k + b] += 1;
        wh[b * k + a] += 1;
      }
    }
    if (y > 0) {
      const prev = row - width;
      for (let x = 0; x < width; x++) {
        const a = baseIdx[prev + x];
        const b = baseIdx[row + x];
        if (a !== b) {
          wv[a * k + b] += 1;
          wv[b * k + a] += 1;
        }
      }
    }
  }
  return { wh, wv };
}

// Optimize ordering of subset `nodes` (indices into 0..K-1) for Maximum Adjacent Weight (TSP) with greedy + 2-opt + relocate.
function orderTsp(nodes, W, k) {
  const m = nodes.length;
  if (m <= 2) return nodes.slice();

  // Build greedy double-ended path starting from the heaviest edge.
  let bestU = 0, bestV = 1, bestW = -1;
  for (let i = 0; i < m; i++) {
    const u = nodes[i];
    for (let j = i + 1; j < m; j++) {
      const w = W[u * k + nodes[j]];
      if (w > bestW) { bestW = w; bestU = i; bestV = j; }
    }
  }
  const used = new Uint8Array(m);
  const path = [nodes[bestU], nodes[bestV]];
  used[bestU] = 1;
  used[bestV] = 1;

  for (let step = 2; step < m; step++) {
    const head = path[0];
    const tail = path[path.length - 1];
    let pickIdx = -1;
    let pickFront = false;
    let pickGain = -1;
    for (let i = 0; i < m; i++) {
      if (used[i]) continue;
      const u = nodes[i];
      const wf = W[u * k + head];
      if (wf > pickGain) { pickGain = wf; pickIdx = i; pickFront = true; }
      const wb = W[tail * k + u];
      if (wb > pickGain) { pickGain = wb; pickIdx = i; pickFront = false; }
    }
    used[pickIdx] = 1;
    if (pickFront) path.unshift(nodes[pickIdx]);
    else path.push(nodes[pickIdx]);
  }

  // Deterministic 2-opt + 1-node relocate local search maximizing adjacent edge weights.
  for (let pass = 0; pass < 40; pass++) {
    let improved = false;
    for (let i = 0; i < m - 1; i++) {
      for (let j = i + 2; j < m; j++) {
        const a = path[i], b = path[i + 1], c = path[j];
        const d = j + 1 < m ? path[j + 1] : -1;
        const cur = W[a * k + b] + (d >= 0 ? W[c * k + d] : 0);
        const nxt = W[a * k + c] + (d >= 0 ? W[b * k + d] : 0);
        if (nxt > cur + 1e-9) {
          for (let l = i + 1, r = j; l < r; l++, r--) {
            const tmp = path[l]; path[l] = path[r]; path[r] = tmp;
          }
          improved = true;
        }
      }
    }
    // 1-node relocate
    for (let i = 0; i < m; i++) {
      const u = path[i];
      const prev = i > 0 ? path[i - 1] : -1;
      const next = i + 1 < m ? path[i + 1] : -1;
      const removeDelta = (prev >= 0 && next >= 0 ? W[prev * k + next] : 0)
        - (prev >= 0 ? W[prev * k + u] : 0)
        - (next >= 0 ? W[u * k + next] : 0);
      let bestPos = -1;
      let bestGain = 1e-9;
      for (let j = 0; j <= m; j++) {
        if (j === i || j === i + 1) continue;
        const left = j > 0 ? path[j - 1] : -1;
        const right = j < m ? path[j] : -1;
        const addDelta = (left >= 0 ? W[left * k + u] : 0)
          + (right >= 0 ? W[u * k + right] : 0)
          - (left >= 0 && right >= 0 ? W[left * k + right] : 0);
        const gain = removeDelta + addDelta;
        if (gain > bestGain) { bestGain = gain; bestPos = j; }
      }
      if (bestPos >= 0) {
        path.splice(i, 1);
        const ins = bestPos > i ? bestPos - 1 : bestPos;
        path.splice(ins, 0, u);
        improved = true;
      }
    }
    if (!improved) break;
  }
  return path;
}

// Optimize ordering of `nodes` minimizing sum W[u,v] * log2(1 + |pos[u] - pos[v]|).
function orderMinLA(nodes, W, k) {
  const m = nodes.length;
  if (m <= 2) return nodes.slice();

  const deg = new Float64Array(m);
  const adj = Array.from({ length: m }, () => []);
  for (let i = 0; i < m; i++) {
    const u = nodes[i];
    let s = 0;
    for (let j = 0; j < m; j++) {
      if (i === j) continue;
      const w = W[u * k + nodes[j]];
      if (w > 0) { s += w; adj[i].push(j, w); }
    }
    deg[i] = s;
  }

  const orderByDeg = Array.from({ length: m }, (_, i) => i).sort((a, b) => deg[b] - deg[a] || a - b);
  const placed = [orderByDeg[0]];
  const pos = new Int32Array(m).fill(-1);
  pos[orderByDeg[0]] = 0;

  for (let step = 1; step < m; step++) {
    const u = orderByDeg[step];
    const nb = adj[u];
    let bestIns = placed.length;
    let bestCost = Infinity;
    for (let ins = 0; ins <= placed.length; ins++) {
      let c = 0;
      for (let e = 0; e < nb.length; e += 2) {
        const pv = pos[nb[e]];
        if (pv < 0) continue;
        c += nb[e + 1] * LOG2_DIST[pv < ins ? ins - pv : pv + 1 - ins];
      }
      if (c < bestCost) { bestCost = c; bestIns = ins; }
    }
    placed.splice(bestIns, 0, u);
    for (let i = bestIns; i < placed.length; i++) pos[placed[i]] = i;
  }

  const maxPasses = m <= 48 ? 16 : m <= 96 ? 8 : 4;
  for (let pass = 0; pass < maxPasses; pass++) {
    let improved = false;
    for (let p = 0; p < m; p++) {
      const u = placed[p];
      const nb = adj[u];
      if (nb.length === 0) continue;
      let bestQ = p;
      let bestDelta = -1e-9;
      for (let q = 0; q < m; q++) {
        if (q === p) continue;
        const v = placed[q];
        const nbv = adj[v];
        let delta = 0;
        for (let e = 0; e < nb.length; e += 2) {
          const wNode = nb[e];
          if (wNode === v) continue;
          const pw = pos[wNode];
          delta += nb[e + 1] * (LOG2_DIST[q > pw ? q - pw : pw - q] - LOG2_DIST[p > pw ? p - pw : pw - p]);
        }
        for (let e = 0; e < nbv.length; e += 2) {
          const wNode = nbv[e];
          if (wNode === u) continue;
          const pw = pos[wNode];
          delta += nbv[e + 1] * (LOG2_DIST[p > pw ? p - pw : pw - p] - LOG2_DIST[q > pw ? q - pw : pw - q]);
        }
        if (delta < bestDelta) { bestDelta = delta; bestQ = q; }
      }
      if (bestQ !== p) {
        const v = placed[bestQ];
        placed[p] = v; placed[bestQ] = u;
        pos[u] = bestQ; pos[v] = p;
        improved = true;
      }
    }
    if (!improved) break;
  }
  return placed.map((i) => nodes[i]);
}

function buildPaletteForm(colours, baseIdx, perm, label) {
  const k = perm.length;
  const plte = new Uint8Array(k * 3);
  const inv = new Uint8Array(k);
  let lastTrans = 0;
  for (let i = 0; i < k; i++) {
    const c = colours[perm[i]];
    inv[perm[i]] = i;
    plte[i * 3] = c.r;
    plte[i * 3 + 1] = c.g;
    plte[i * 3 + 2] = c.b;
    if (c.a !== 255) lastTrans = i + 1;
  }
  let trns = null;
  if (lastTrans > 0) {
    trns = new Uint8Array(lastTrans);
    for (let i = 0; i < lastTrans; i++) trns[i] = colours[perm[i]].a;
  }
  const n = baseIdx.length;
  const samples = new Uint8Array(n);
  for (let i = 0; i < n; i++) samples[i] = inv[baseIdx[i]];
  const chunkOverhead = (12 + plte.length) + (trns === null ? 0 : 12 + trns.length);
  return {
    label,
    colourType: 3,
    bpp: 1,
    samples,
    plte,
    trns,
    chunkOverhead,
    numColors: k,
  };
}

export function buildCandidateForms(rgba, width, height) {
  const { allOpaque, allGrey, trnsKey, colours } = analyzeRgba(rgba);
  const forms = [];

  // Type 0 greyscale (bpp=1, no PLTE overhead, natural luminance order) strictly dominates Type 3 palettes.
  if (allGrey && (allOpaque || trnsKey !== null)) {
    const trns = trnsKey !== null ? Uint8Array.of(0, trnsKey) : null;
    forms.push({
      label: trns ? 'ct0-trns' : 'ct0',
      colourType: 0,
      bpp: 1,
      samples: samplesOf(rgba, 0),
      plte: null,
      trns,
      chunkOverhead: trns === null ? 0 : 12 + trns.length,
      numColors: colours !== null ? colours.length : 999999,
    });
    return forms;
  }

  if (colours !== null) {
    const k = colours.length;
    const keyToBase = new Map();
    for (let i = 0; i < k; i++) keyToBase.set(colours[i].key, i);

    const n = width * height;
    const baseIdx = new Uint8Array(n);
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const key = ((rgba[d + 3] << 24) | (rgba[d + 2] << 16) | (rgba[d + 1] << 8) | rgba[d]) >>> 0;
      baseIdx[i] = keyToBase.get(key);
    }

    // Partition into transparent (a < 255) and opaque (a === 255) so tRNS stays minimal.
    const transNodes = [];
    const opaqueNodes = [];
    for (let i = 0; i < k; i++) {
      if (colours[i].a !== 255) transNodes.push(i);
      else opaqueNodes.push(i);
    }

    const lum = (i) => 299 * colours[i].r + 587 * colours[i].g + 114 * colours[i].b;
    const { wh, wv } = computeCooccurrence(baseIdx, width, height, k);
    const whv = new Float64Array(k * k);
    for (let i = 0; i < k * k; i++) whv[i] = wh[i] + wv[i];

    const seenPerm = new Set();
    const addPerm = (perm, label) => {
      const sig = perm.join(',');
      if (seenPerm.has(sig)) return;
      seenPerm.add(sig);
      forms.push(buildPaletteForm(colours, baseIdx, perm, label));
    };

    const freqPerm = [
      ...transNodes.slice().sort((a, b) => colours[a].a - colours[b].a || colours[b].count - colours[a].count || a - b),
      ...opaqueNodes.slice().sort((a, b) => colours[b].count - colours[a].count || a - b),
    ];
    addPerm(freqPerm, 'pal-freq');

    // Pin index 0 = most frequent background color (aligns with 0x00 filter byte) and sort remaining colors by luminance!
    if (opaqueNodes.length >= 2) {
      const opByFreq = opaqueNodes.slice().sort((a, b) => colours[b].count - colours[a].count || a - b);
      const opRestLum = opByFreq.slice(1).sort((a, b) => lum(a) - lum(b) || a - b);
      const freq0LumaPerm = [
        ...transNodes.slice().sort((a, b) => colours[a].a - colours[b].a || colours[b].count - colours[a].count || a - b),
        opByFreq[0],
        ...opRestLum,
      ];
      addPerm(freq0LumaPerm, 'pal-freq0-luma');
    }

    const lumaPerm = [
      ...transNodes.slice().sort((a, b) => colours[a].a - colours[b].a || lum(a) - lum(b) || a - b),
      ...opaqueNodes.slice().sort((a, b) => lum(a) - lum(b) || a - b),
    ];
    addPerm(lumaPerm, 'pal-luma');

    const tspPerm = [...orderTsp(transNodes, whv, k), ...orderTsp(opaqueNodes, whv, k)];
    addPerm(tspPerm, 'pal-tsp');

    const minlaLogPerm = [...orderMinLA(transNodes, whv, k), ...orderMinLA(opaqueNodes, whv, k)];
    addPerm(minlaLogPerm, 'pal-minla-log');

    // If not greyscale, palette (bpp=1) strictly dominates RGB/RGBA (bpp=3/4).
    if (!allGrey) return forms;
  }

  // Direct channel form (Type 0, 2, 4, or 6)
  let ct;
  let trns = null;
  if (allGrey) {
    ct = allOpaque || trnsKey !== null ? 0 : 4;
    if (trnsKey !== null) trns = Uint8Array.of(0, trnsKey);
  } else {
    ct = allOpaque || trnsKey !== null ? 2 : 6;
    if (trnsKey !== null) {
      trns = Uint8Array.of(0, (trnsKey >>> 16) & 255, 0, (trnsKey >>> 8) & 255, 0, trnsKey & 255);
    }
  }
  const bpp = ct === 0 ? 1 : ct === 4 ? 2 : ct === 2 ? 3 : 4;
  forms.push({
    label: `ct${ct}${trns ? '-trns' : ''}`,
    colourType: ct,
    bpp,
    samples: samplesOf(rgba, ct),
    plte: null,
    trns,
    chunkOverhead: trns === null ? 0 : 12 + trns.length,
    numColors: colours !== null ? colours.length : 999999,
  });

  return forms;
}
