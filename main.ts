// Deterministic lossless PNG compressor for png-squeeze-01.
// 1. Optimal lossless color-type reduction (types 0, 2, 3, 4, 6; bit depth 8) + freq/luma/co-occurrence TSP/MinLA palettes.
// 2. Two-stage multi-scale filter selection: cheap fixed/pairs screened at level 4, top 2 + lz77 + boundary-snapped
//    strip brute (s128/s64/s32) + per-row brute (bpp <= 2) accurately ranked at level 6 (default + filtered).
// 3. Pure-JS Zopfli-style Optimal Deflate (RFC 1951: deep hash-chain LZ77, checkpointed dynamic block splitting,
//    photo-aware Z_FILTERED-style warm-start, iterative Viterbi DP, zero-rematch post-Viterbi split+re-opt,
//    Package-Merge canonical Huffman + 4x4 RLE header optimization) raced against node:zlib level 9 (def/flt/rle).
// 4. 100% deterministic 3-tier set-wide complexity-weighted work budget across all 8 images (zero wall-clock branching).

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync } from 'node:zlib';
import { buildCandidateForms } from './color.mjs';
import { optimalDeflateZlib } from './deflate.mjs';
import {
  filterFixed,
  filterLz77IncFromPre,
  filterMinsumFromPre,
  filterPairsFromPre,
  filterRowBrute,
  filterStripBrute,
  precomputeFixedRows,
} from './filter.mjs';
import { decodePng, encodePng } from './png.mjs';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const ZLIB_FAST = { level: 4, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY };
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

  const considerL6 = (form: ColorForm, filterName: string, raw: Uint8Array, rankPenalty = 1.0) => {
    const z = deflateSync(raw, ZLIB_L6_DEF);
    const idat = new Uint8Array(z.buffer, z.byteOffset, z.length);
    const totalBytes = idat.length + form.chunkOverhead;
    pool.push({
      form,
      filterName,
      raw,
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
      // Unfiltered (f0) on pal-freq preserves cross-row glyph/icon/checkerboard matches under Optimal Deflate!
      // Filtered palette forms only beat f0 under deep deflate if they beat f0 by >10% at L6.
      considerL6(form, 'f0', filterFixed(samples, width, height, bpp, 0), 1.0);
      if (form.label === 'pal-minla-log') {
        const pre = precomputeFixedRows(samples, width, height, bpp);
        considerL6(form, 'f1', pre[1], 1.10);
        considerL6(form, 'minsum', filterMinsumFromPre(pre, height, rowSize), 1.10);
      }
    } else {
      const pre = precomputeFixedRows(samples, width, height, bpp);

      // Stage A: fast level-4 triage over fixed filters & pairs, promote top 2 to accurate level-6 ranking!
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

      considerL6(form, cheap[0].name, cheap[0].raw);
      considerL6(form, cheap[1].name, cheap[1].raw);

      // Stage B: adaptive filters ranked accurately at level 6
      considerL6(form, 'lz77', filterLz77IncFromPre(pre, height, rowSize, bpp, 6));

      // On compact/medium UI screenshots, strip-snapped filters beat raw f0 more under Optimal Deflate than L6 predicts.
      const stripBonus = (bpp >= 3 && cheap[0].bytes <= 95000) ? 0.992 : 1.0;
      if (cheap[0].bytes <= 95000) {
        // Compact/medium UI-heavy screenshot: s32-snap isolates 24-44px title bars, taskbars & shadows!
        considerL6(form, 's128-snap', filterStripBrute(pre, height, rowSize, 128, 4, 32768, true), stripBonus);
        considerL6(form, 's64-snap', filterStripBrute(pre, height, rowSize, 64, 4, 32768, true), stripBonus);
        considerL6(form, 's32-snap', filterStripBrute(pre, height, rowSize, 32, 4, 32768, true), stripBonus);
      } else if (cheap[0].bytes <= 180000) {
        considerL6(form, 's128-snap', filterStripBrute(pre, height, rowSize, 128, 4, 32768, true), stripBonus);
        considerL6(form, 's64-snap', filterStripBrute(pre, height, rowSize, 64, 3, 16384, true), stripBonus);
      } else {
        // Huge full-screen photo (>180 KB): fast coarse strip check saves ~1.5s while lz77/f4 dominate!
        considerL6(form, 's128-snap', filterStripBrute(pre, height, rowSize, 128, 3, 16384, true), stripBonus);
      }

      if (bpp <= 2) {
        considerL6(form, 'row-brute', filterRowBrute(pre, height, rowSize, 3, 8192));
      }
    }
  }

  pool.sort((a, b) => a.rankScore - b.rankScore || a.totalBytes - b.totalBytes || a.form.label.localeCompare(b.form.label) || a.filterName.localeCompare(b.filterName));

  // Re-rank top 2 distinct candidates with level-6 Z_FILTERED (skip on palette f0 where default dominates)
  const finalists: ScreenedCandidate[] = [];
  const seen = new Set<string>();
  for (let i = 0; i < pool.length && finalists.length < 2; i++) {
    const c = pool[i];
    const key = `${c.form.label}:${c.filterName}`;
    if (seen.has(key)) continue;
    seen.add(key);

    let bestIdat = c.bestIdat;
    let totalBytes = c.totalBytes;
    if (c.form.colourType !== 3) {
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
// Keeps ALL 8-image sets (even worst-case full-screen photo sets) strictly under 35s on 1 CPU!
let totalCompKB = 0;
for (let i = 0; i < plans.length; i++) totalCompKB += plans[i].candidates[0].bestIdat.length / 1024;
const tier = totalCompKB > 1050 ? 2 : totalCompKB > 800 ? 1 : 0;

for (let idx = 0; idx < plans.length; idx++) {
  const plan = plans[idx];
  const best = plan.candidates[0];
  const rawMB = best.raw.length / 1000000;
  const compKB = best.bestIdat.length / 1024;

  let numIters: number;
  let maxChain: number;
  let maxBlocks: number;
  let fastChain = 18;
  let allowReOpt = true;

  if (rawMB <= 1.05 && compKB <= 45) {
    // Palette / compact grey: huge per-byte score leverage, converges cleanly by iter 7-9!
    numIters = tier === 2 ? 7 : tier === 1 ? 8 : 9;
    maxChain = tier === 2 ? 80 : 112;
    maxBlocks = 20;
  } else if (rawMB <= 1.05) {
    // Large greyscale (photo-heavy)
    numIters = tier === 2 ? 8 : tier === 1 ? 9 : 10;
    maxChain = tier === 2 ? 48 : tier === 1 ? 56 : 72;
    maxBlocks = 22;
  } else if (compKB <= 80) {
    // Medium RGB / RGBA (UI-heavy: converges rapidly by iter 6-7!)
    numIters = tier >= 1 ? 6 : 7;
    maxChain = tier === 2 ? 48 : tier === 1 ? 56 : 64;
    maxBlocks = 22;
  } else if (compKB <= 220) {
    // Hybrid photo+UI RGB / RGBA (9-12 iters + fastChain=18 unlocks deep convergence!)
    numIters = tier === 2 ? 9 : tier === 1 ? 10 : 12;
    maxChain = tier === 2 ? 48 : tier === 1 ? 56 : 72;
    maxBlocks = 24;
  } else {
    // Full-screen photo RGB / RGBA (220-600 KB): shallow chain + killShort warm-start
    numIters = tier === 2 ? 8 : 9;
    maxChain = 32;
    maxBlocks = 24;
    fastChain = 12;
    allowReOpt = false;
  }

  let winForm = best.form;
  let winIdat = best.bestIdat;
  let winTotal = best.totalBytes;

  const opt1 = optimalDeflateZlib(best.raw, { numIters, maxChain, maxBlocks, fastChain, allowReOpt });
  if (opt1.length + best.form.chunkOverhead < winTotal) {
    winForm = best.form;
    winIdat = opt1;
    winTotal = opt1.length + best.form.chunkOverhead;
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
