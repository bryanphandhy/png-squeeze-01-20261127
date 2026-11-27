// Deterministic lossless PNG compressor for png-squeeze-01.
// 1. Optimal lossless color-type reduction (types 0, 2, 3, 4, 6; bit depth 8) + freq/freq0-luma/luma/TSP/MinLA palettes.
// 2. Multi-scale filter selection: fast L3 triage on fixed/pairs -> L6 (default + Z_FILTERED) ranking over
//    5-state Viterbi Strip DP + boundary snapping, fast Lookahead Band Refinement, incremental 32KB LZ77,
//    and per-row brute force (bpp <= 2).
// 3. Pure-JS Zopfli-style Optimal Deflate (Period-bpp Run-Bucket BT3 + continuous cross-block state + k*rowSize checks,
//    fast hash-chain photo mode, global 1D DP block splitting, Dual-Basin iterative Viterbi DP with Exact-258 polish,
//    Package-Merge canonical Huffman + 4x4 RLE header optimization) raced against node:zlib level 9 (def/flt/rle).
// 4. 100% deterministic 3-tier set-wide complexity-weighted work budget across all 8 images (zero wall-clock branching).

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync } from 'node:zlib';
import { buildCandidateForms } from './color.mjs';
import { optimalDeflateZlib } from './deflate.mjs';
import {
  filterFixed,
  filterLookaheadBands,
  filterLz77IncFromPre,
  filterPairsFromPre,
  filterRowBrute,
  filterViterbiStrip,
  precomputeFixedRows,
} from './filter.mjs';
import { decodePng, encodePng } from './png.mjs';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const ZLIB_FAST = { level: 3, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY };
const ZLIB_L6_DEF = { level: 6, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY };
const ZLIB_L6_FLT = { level: 6, memLevel: 9, strategy: constants.Z_FILTERED };
const ZLIB_L9_DEF = { level: 9, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY };
const ZLIB_L9_FLT = { level: 9, memLevel: 9, strategy: constants.Z_FILTERED };
const ZLIB_L9_RLE = { level: 9, memLevel: 9, strategy: constants.Z_RLE };

interface ColorForm {
  label: string;
  colourType: number;
  bpp: number;
  samples: Uint8Array;
  plte: Uint8Array | null;
  trns: Uint8Array | null;
  chunkOverhead: number;
  numColors: number;
}

interface ScreenedCandidate {
  form: ColorForm;
  filterName: string;
  raw: Uint8Array;
  rowSize: number;
  bestIdat: Uint8Array;
  totalBytes: number;
  rankScore: number;
}

interface ImagePlan {
  id: string;
  width: number;
  height: number;
  candidates: ScreenedCandidate[];
}

function screenImage(id: string, rgba: Uint8Array, width: number, height: number): ImagePlan {
  const forms = buildCandidateForms(rgba, width, height) as ColorForm[];
  const pool: ScreenedCandidate[] = [];

  const considerL6 = (form: ColorForm, filterName: string, raw: Uint8Array, rowSize: number, rankPenalty = 1.0) => {
    const z = deflateSync(raw, ZLIB_L6_DEF);
    const idat = new Uint8Array(z.buffer, z.byteOffset, z.length);
    const totalBytes = idat.length + form.chunkOverhead;
    pool.push({
      form,
      filterName,
      raw,
      rowSize,
      bestIdat: idat,
      totalBytes,
      rankScore: totalBytes * rankPenalty,
    });
  };

  for (let fi = 0; fi < forms.length; fi++) {
    const form = forms[fi];
    const { samples, bpp, colourType } = form;
    const rowSize = width * bpp + 1;

    if (colourType === 3) {
      if (form.label === 'pal-freq' || form.label === 'pal-freq0-luma') {
        const pre = precomputeFixedRows(samples, width, height, bpp);
        considerL6(form, 'f0', pre[0], rowSize, 1.0);
        considerL6(form, 'vit16', filterViterbiStrip(pre, height, rowSize, 16, 3, 16384, 3, 1), rowSize, 1.005);
      } else {
        considerL6(form, 'f0', filterFixed(samples, width, height, bpp, 0), rowSize, 1.0);
      }
    } else {
      const pre = precomputeFixedRows(samples, width, height, bpp);

      const cheap: { name: string; raw: Uint8Array; bytes: number }[] = [];
      const addCheap = (name: string, raw: Uint8Array) => {
        cheap.push({ name, raw, bytes: deflateSync(raw, ZLIB_FAST).length });
      };
      addCheap('f0', pre[0]);
      addCheap('f1', pre[1]);
      addCheap('f2', pre[2]);
      addCheap('f4', pre[4]);
      if (cheap[3].bytes < cheap[0].bytes * 0.75) addCheap('f3', pre[3]);
      addCheap('pairs', filterPairsFromPre(pre, height, rowSize));
      cheap.sort((a, b) => a.bytes - b.bytes || a.name.localeCompare(b.name));

      considerL6(form, cheap[0].name, cheap[0].raw, rowSize);
      considerL6(form, cheap[1].name, cheap[1].raw, rowSize);

      if (bpp <= 2) {
        if (cheap[0].bytes > 60000) {
          const rb = filterRowBrute(pre, height, rowSize, 4, 16384);
          considerL6(form, 'row-brute', rb, rowSize);
          considerL6(form, 'la-rb', filterLookaheadBands(pre, rb, height, rowSize, [16], 3, 16384, true, 0), rowSize);
        } else {
          considerL6(form, 'lz77', filterLz77IncFromPre(pre, height, rowSize, bpp, 4), rowSize);
          if (cheap[0].name !== 'f0' || cheap[0].bytes > 35000) {
            considerL6(form, 'vit16', filterViterbiStrip(pre, height, rowSize, 16, 3, 16384, 3, 1), rowSize);
            considerL6(form, 'row-brute', filterRowBrute(pre, height, rowSize, 4, 16384), rowSize);
          }
        }
      } else {
        if (cheap[0].bytes > 95000) {
          considerL6(form, 'lz77', filterLz77IncFromPre(pre, height, rowSize, bpp, 4), rowSize);
        }
        if (cheap[0].bytes <= 190000) {
          const stripBonus = cheap[0].bytes <= 95000 ? 0.992 : 1.0;
          considerL6(form, 'vit16', filterViterbiStrip(pre, height, rowSize, 16, 3, 16384, 3, 1), rowSize, stripBonus);
        }
      }
    }
  }

  pool.sort((a, b) => a.rankScore - b.rankScore || a.totalBytes - b.totalBytes || a.form.label.localeCompare(b.form.label) || a.filterName.localeCompare(b.filterName));

  // Re-rank top 2 distinct candidates with level-6 Z_FILTERED (crucial for f2/f4 photo bands!)
  const finalists: ScreenedCandidate[] = [];
  const seen = new Set<string>();
  for (let i = 0; i < pool.length && finalists.length < 2; i++) {
    const c = pool[i];
    const key = `${c.form.label}:${c.filterName}`;
    if (seen.has(key)) continue;
    seen.add(key);

    let bestIdat = c.bestIdat;
    let totalBytes = c.totalBytes;
    if (c.filterName !== 'f0') {
      const zFlt = deflateSync(c.raw, ZLIB_L6_FLT);
      if (zFlt.length < bestIdat.length) {
        bestIdat = new Uint8Array(zFlt.buffer, zFlt.byteOffset, zFlt.length);
        totalBytes = bestIdat.length + c.form.chunkOverhead;
      }
    }
    const pen = c.rankScore / Math.max(1, c.totalBytes);
    finalists.push({
      ...c,
      bestIdat,
      totalBytes,
      rankScore: totalBytes * pen,
    });
  }

  finalists.sort((a, b) => a.rankScore - b.rankScore || a.totalBytes - b.totalBytes || a.form.label.localeCompare(b.form.label) || a.filterName.localeCompare(b.filterName));
  return { id, width, height, candidates: finalists };
}

const ids = readdirSync(INPUT_DIR).sort();
const plans: ImagePlan[] = [];

for (let idx = 0; idx < ids.length; idx++) {
  const id = ids[idx];
  const inBytes = new Uint8Array(readFileSync(join(INPUT_DIR, id, 'image.png')));
  const { width, height, rgba } = decodePng(inBytes);
  plans.push(screenImage(id, rgba, width, height));
}

// Deterministic 3-tier set-wide complexity-weighted Optimal Deflate allocation across all instances.
// Keeps ALL 8-image sets (even worst-case full-screen photo sets) strictly under 40s on 1 CPU!
let totalCompKB = 0;
for (let i = 0; i < plans.length; i++) totalCompKB += plans[i].candidates[0].bestIdat.length / 1024;
const tier = totalCompKB > 950 ? 2 : totalCompKB > 650 ? 1 : 0;

for (let idx = 0; idx < plans.length; idx++) {
  const plan = plans[idx];
  const best = plan.candidates[0];
  const rawMB = best.raw.length / 1000000;
  const compKB = best.bestIdat.length / 1024;

  let numIters: number;
  let maxChain: number;
  let maxBlocks: number;
  let fastChain = 16;
  let allowReOpt = false;

  if (rawMB <= 1.05 && compKB <= 45) {
    numIters = tier === 0 ? 7 : 6;
    maxChain = tier === 0 ? 64 : tier === 1 ? 56 : 48;
    maxBlocks = tier === 2 ? 24 : 28;
    fastChain = tier === 0 ? 16 : 14;
    allowReOpt = tier === 0;
  } else if (rawMB <= 1.05) {
    numIters = 6;
    maxChain = tier === 0 ? 56 : tier === 1 ? 48 : 40;
    maxBlocks = tier === 0 ? 24 : 20;
    fastChain = tier === 0 ? 14 : 12;
  } else if (compKB <= 80) {
    numIters = tier === 0 ? 7 : 6;
    maxChain = tier === 0 ? 64 : tier === 1 ? 56 : 48;
    maxBlocks = tier === 0 ? 28 : 24;
    fastChain = tier === 0 ? 16 : 14;
  } else if (compKB <= 200) {
    numIters = tier === 2 ? 6 : 7;
    maxChain = tier === 0 ? 48 : tier === 1 ? 40 : 32;
    maxBlocks = tier === 0 ? 26 : tier === 1 ? 22 : 20;
    fastChain = tier === 0 ? 14 : tier === 1 ? 12 : 10;
  } else {
    // Huge full-screen photo RGB / RGBA (200-620 KB): fast hash-chain photo mode (maxChain<=28)!
    numIters = tier === 2 ? 6 : 7;
    maxChain = 20;
    maxBlocks = tier === 2 ? 14 : 16;
    fastChain = 10;
  }

  let winForm = best.form;
  let winIdat = best.bestIdat;
  let winTotal = best.totalBytes;

  const opt1 = optimalDeflateZlib(best.raw, {
    numIters,
    maxChain,
    maxBlocks,
    fastChain,
    allowReOpt,
    rowSize: best.rowSize,
    bpp: best.form.bpp,
  });
  if (opt1.length + best.form.chunkOverhead < winTotal) {
    winForm = best.form;
    winIdat = opt1;
    winTotal = opt1.length + best.form.chunkOverhead;
  }

  // Dual-finalist racing on filtered palette images (e.g. pal-freq:vit16 vs pal-freq0-luma:vit16) on Tier 0
  if (tier === 0 && best.form.colourType === 3 && best.filterName !== 'f0' && plan.candidates.length >= 2) {
    const alt = plan.candidates[1];
    if (alt.totalBytes <= best.totalBytes * 1.015) {
      const opt2 = optimalDeflateZlib(alt.raw, {
        numIters: 6,
        maxChain: 64,
        maxBlocks: 28,
        fastChain: 14,
        allowReOpt: false,
        rowSize: alt.rowSize,
        bpp: alt.form.bpp,
      });
      if (opt2.length + alt.form.chunkOverhead < winTotal) {
        winForm = alt.form;
        winIdat = opt2;
        winTotal = opt2.length + alt.form.chunkOverhead;
      }
    }
  }

  // Race against multi-strategy zlib-9 (default / filtered / RLE) if opt1 gain is narrow
  if (opt1.length > best.bestIdat.length * 0.96) {
    for (const zOpt of [ZLIB_L9_DEF, ZLIB_L9_FLT, ZLIB_L9_RLE]) {
      const z = deflateSync(best.raw, zOpt);
      if (z.length + best.form.chunkOverhead < winTotal) {
        winForm = best.form;
        winIdat = new Uint8Array(z.buffer, z.byteOffset, z.length);
        winTotal = z.length + best.form.chunkOverhead;
      }
    }
  }

  const outPng = encodePng(plan.width, plan.height, winForm.colourType, winForm.plte, winForm.trns, winIdat);
  mkdirSync(join(OUTPUT_DIR, plan.id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, plan.id, 'image.png'), outPng);
}
