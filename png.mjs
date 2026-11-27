// Fast lossless PNG decoder/encoder and row filters (bit depth 8, types 0, 2, 3, 4, 6).
import { inflateSync } from 'node:zlib';

export const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
export const CHANNELS = Object.freeze({ 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 });

const CRC_TABLE = new Int32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
  CRC_TABLE[n] = c;
}

export function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

export function adler32(bytes, start = 0, end = bytes.length) {
  let a = 1;
  let b = 0;
  let i = start;
  while (i < end) {
    const lim = i + 5552 < end ? i + 5552 : end;
    for (; i < lim; i++) {
      a += bytes[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

export function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

export function encodePng(width, height, colourType, plte, trns, idat) {
  const chunks = [['IHDR', ihdrOf(width, height, colourType)]];
  if (plte !== null) chunks.push(['PLTE', plte]);
  if (trns !== null) chunks.push(['tRNS', trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);

  let size = 8;
  for (let k = 0; k < chunks.length; k++) size += 12 + chunks[k][1].length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = 8;
  for (let k = 0; k < chunks.length; k++) {
    const type = chunks[k][0];
    const data = chunks[k][1];
    const len = data.length;
    view.setUint32(at, len);
    out[at + 4] = type.charCodeAt(0);
    out[at + 5] = type.charCodeAt(1);
    out[at + 6] = type.charCodeAt(2);
    out[at + 7] = type.charCodeAt(3);
    out.set(data, at + 8);
    view.setUint32(at + 8 + len, crc32(out, at + 4, at + 8 + len));
    at += 12 + len;
  }
  return out;
}

export function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

export function filterRow(type, samples, rowOff, prevOff, stride, bpp, out, outOff) {
  if (type === 0) {
    out.set(samples.subarray(rowOff, rowOff + stride), outOff);
  } else if (type === 1) {
    for (let i = 0; i < bpp; i++) out[outOff + i] = samples[rowOff + i];
    for (let i = bpp; i < stride; i++) out[outOff + i] = samples[rowOff + i] - samples[rowOff + i - bpp];
  } else if (type === 2) {
    if (prevOff < 0) {
      out.set(samples.subarray(rowOff, rowOff + stride), outOff);
    } else {
      for (let i = 0; i < stride; i++) out[outOff + i] = samples[rowOff + i] - samples[prevOff + i];
    }
  } else if (type === 3) {
    if (prevOff < 0) {
      for (let i = 0; i < bpp; i++) out[outOff + i] = samples[rowOff + i];
      for (let i = bpp; i < stride; i++) out[outOff + i] = samples[rowOff + i] - (samples[rowOff + i - bpp] >> 1);
    } else {
      for (let i = 0; i < bpp; i++) out[outOff + i] = samples[rowOff + i] - (samples[prevOff + i] >> 1);
      for (let i = bpp; i < stride; i++) {
        out[outOff + i] = samples[rowOff + i] - ((samples[rowOff + i - bpp] + samples[prevOff + i]) >> 1);
      }
    }
  } else {
    if (prevOff < 0) {
      for (let i = 0; i < bpp; i++) out[outOff + i] = samples[rowOff + i];
      for (let i = bpp; i < stride; i++) out[outOff + i] = samples[rowOff + i] - samples[rowOff + i - bpp];
    } else {
      for (let i = 0; i < bpp; i++) out[outOff + i] = samples[rowOff + i] - samples[prevOff + i];
      for (let i = bpp; i < stride; i++) {
        const a = samples[rowOff + i - bpp];
        const b = samples[prevOff + i];
        const c = samples[prevOff + i - bpp];
        const p = a + b - c;
        const pa = p > a ? p - a : a - p;
        const pb = p > b ? p - b : b - p;
        const pc = p > c ? p - c : c - p;
        const pr = pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
        out[outOff + i] = samples[rowOff + i] - pr;
      }
    }
  }
}

export function decodePng(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let width = 0;
  let height = 0;
  let colourType = 6;
  let palette = null;
  let trns = null;
  const idatParts = [];
  while (at < bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      width = dv.getUint32(0);
      height = dv.getUint32(4);
      colourType = data[9];
    } else if (type === 'PLTE') {
      palette = data;
    } else if (type === 'tRNS') {
      trns = data;
    } else if (type === 'IDAT') {
      idatParts.push(data);
    } else if (type === 'IEND') {
      break;
    }
  }
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const raw = inflateSync(idatParts.length === 1 ? idatParts[0] : Buffer.concat(idatParts));
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const src = y * (stride + 1);
    const ft = raw[src];
    const sOff = src + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) {
      samples.set(raw.subarray(sOff, sOff + stride), o);
    } else if (ft === 1) {
      for (let i = 0; i < bpp; i++) samples[o + i] = raw[sOff + i];
      for (let i = bpp; i < stride; i++) samples[o + i] = raw[sOff + i] + samples[o + i - bpp];
    } else if (ft === 2) {
      if (y === 0) samples.set(raw.subarray(sOff, sOff + stride), o);
      else for (let i = 0; i < stride; i++) samples[o + i] = raw[sOff + i] + samples[p + i];
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        samples[o + i] = raw[sOff + i] + ((a + b) >> 1);
      }
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[sOff + i] + paeth(a, b, c);
      }
    }
  }
  if (colourType === 6) return { width, height, rgba: samples };
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      const r = samples[s], g = samples[s + 1], b = samples[s + 2];
      rgba[d] = r; rgba[d + 1] = g; rgba[d + 2] = b;
      rgba[d + 3] = ((r << 16) | (g << 8) | b) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      const g = samples[s];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i] * 4;
      rgba[d] = lut[e]; rgba[d + 1] = lut[e + 1]; rgba[d + 2] = lut[e + 2]; rgba[d + 3] = lut[e + 3];
    }
  }
  return { width, height, rgba };
}
