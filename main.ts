// png-squeeze: a lossless PNG recompressor for 1280x720 RGBA screenshots.
//
// Strategy (written from first principles for this bounty):
//  1. Decode the input PNG to RGBA.
//  2. Reduce the colour form: a palette (<=256 colours, three orderings),
//     grey / grey+alpha, RGB, or RGBA, with a tRNS key when the image allows.
//  3. Choose filters per row-strip: several candidate filterings are built
//     (fixed filters, per-row brute force by real deflate cost, and a
//     greedy strip search), screened by zlib, and the best is kept.
//  4. Compress the filtered stream with a hand-built optimal-parse DEFLATE:
//     multi-candidate hash-chain matching (near / mid / far distances plus
//     structural row-stride distances), a dynamic-programming parse, and
//     length-limited Huffman codes rebuilt from the parse, iterated twice.
//  5. Emit the smallest valid PNG (IHDR, PLTE, tRNS, IDAT, IEND only).
//
// Everything is deterministic: no clock, no randomness, no network, no
// environment-dependent behaviour. Input comes from /input/<id>/image.png
// (or MAKEFUN_INPUT_DIR) and answers go to /output/<id>/image.png
// (or MAKEFUN_OUTPUT_DIR).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync } from 'node:zlib';

// ---------------------------------------------------------------------------
// CRC-32 (PNG chunk checksums), built from the standard polynomial.
// ---------------------------------------------------------------------------
const CRC_TABLE = (() => {
  const table = new Uint32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    table[n] = c >>> 0;
  }
  return table;
})();

function crc32(bytes) {
  let c = 0xffffffff;
  for (let i = 0; i < bytes.length; i++) c = CRC_TABLE[(c ^ bytes[i]) & 255] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}

function u32be(v) {
  return new Uint8Array([(v >>> 24) & 255, (v >>> 16) & 255, (v >>> 8) & 255, v & 255]);
}

function chunk(type, data) {
  const typeBytes = new TextEncoder().encode(type);
  const out = new Uint8Array(12 + data.length);
  out.set(u32be(data.length), 0);
  out.set(typeBytes, 4);
  out.set(data, 8);
  const crcInput = new Uint8Array(4 + data.length);
  crcInput.set(typeBytes, 0);
  crcInput.set(data, 4);
  out.set(u32be(crc32(crcInput)), 8 + data.length);
  return out;
}

// ---------------------------------------------------------------------------
// PNG decoding: bit depth 8, non-interlaced, colour types 0, 2, 3, 4, 6.
// The bounty input is a stored RGBA PNG, but the decoder is general so a
// differently-encoded input still decodes exactly.
// ---------------------------------------------------------------------------
function paethPredictor(left, above, upLeft) {
  const p = left + above - upLeft;
  const pa = Math.abs(p - left);
  const pb = Math.abs(p - above);
  const pc = Math.abs(p - upLeft);
  if (pa <= pb && pa <= pc) return left;
  if (pb <= pc) return above;
  return upLeft;
}

function decodePng(buf) {
  if (buf.length < 8 || buf[0] !== 137 || buf[1] !== 80 || buf[2] !== 78 || buf[3] !== 71) {
    throw new Error('not a PNG');
  }
  let pos = 8;
  let width = 0;
  let height = 0;
  let bitDepth = 0;
  let colourType = 0;
  let interlace = 0;
  let plte = null;
  let trns = null;
  const idatParts = [];
  while (pos + 8 <= buf.length) {
    const len = (buf[pos] << 24) | (buf[pos + 1] << 16) | (buf[pos + 2] << 8) | buf[pos + 3];
    const type = String.fromCharCode(buf[pos + 4], buf[pos + 5], buf[pos + 6], buf[pos + 7]);
    const data = buf.subarray(pos + 8, pos + 8 + len);
    if (type === 'IHDR') {
      width = (data[0] << 24) | (data[1] << 16) | (data[2] << 8) | data[3];
      height = (data[4] << 24) | (data[5] << 16) | (data[6] << 8) | data[7];
      bitDepth = data[8];
      colourType = data[9];
      interlace = data[12];
    } else if (type === 'PLTE') {
      plte = data;
    } else if (type === 'tRNS') {
      trns = data;
    } else if (type === 'IDAT') {
      idatParts.push(data);
    } else if (type === 'IEND') {
      break;
    }
    pos += 12 + len;
  }
  if (bitDepth !== 8 || interlace !== 0) throw new Error('unsupported PNG (bit depth / interlace)');
  const channels = colourType === 0 ? 1 : colourType === 2 ? 3 : colourType === 3 ? 1 : colourType === 4 ? 2 : 4;
  const bpp = channels;
  const totalIdat = idatParts.reduce((a, p) => a + p.length, 0);
  const idat = new Uint8Array(totalIdat);
  let at = 0;
  for (const p of idatParts) {
    idat.set(p, at);
    at += p.length;
  }
  const raw = inflateSync(idat);
  const stride = width * bpp;
  const samples = new Uint8Array(height * stride);
  let prev = null;
  for (let y = 0; y < height; y++) {
    const f = raw[y * (stride + 1)];
    const row = raw.subarray(y * (stride + 1) + 1, (y + 1) * (stride + 1));
    const out = samples.subarray(y * stride, (y + 1) * stride);
    for (let x = 0; x < stride; x++) {
      const a = x >= bpp ? out[x - bpp] : 0;
      const b = prev ? prev[x] : 0;
      const c = prev && x >= bpp ? prev[x - bpp] : 0;
      const v = row[x];
      let r;
      if (f === 0) r = v;
      else if (f === 1) r = (v + a) & 255;
      else if (f === 2) r = (v + b) & 255;
      else if (f === 3) r = (v + ((a + b) >> 1)) & 255;
      else {
        const p = a + b - c;
        const pa = Math.abs(p - a);
        const pb = Math.abs(p - b);
        const pc = Math.abs(p - c);
        const pr = pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
        r = (v + pr) & 255;
      }
      out[x] = r;
    }
    prev = out;
  }
  // Expand the samples to RGBA.
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) {
    rgba.set(samples);
  } else if (colourType === 2) {
    for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += 3) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = 255;
    }
  } else if (colourType === 0) {
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = g;
      rgba[d + 1] = g;
      rgba[d + 2] = g;
      rgba[d + 3] = 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += 2) {
      const g = samples[s];
      rgba[d] = g;
      rgba[d + 1] = g;
      rgba[d + 2] = g;
      rgba[d + 3] = samples[s + 1];
    }
  } else if (colourType === 3) {
    if (!plte) throw new Error('palette PNG without PLTE');
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const idx = samples[i];
      rgba[d] = plte[idx * 3];
      rgba[d + 1] = plte[idx * 3 + 1];
      rgba[d + 2] = plte[idx * 3 + 2];
      rgba[d + 3] = trns && idx < trns.length ? trns[idx] : 255;
    }
  } else {
    throw new Error('unsupported colour type ' + colourType);
  }
  return { width, height, rgba };
}

// ---------------------------------------------------------------------------
// Image analysis: opacity, greyness, and the colour histogram (up to 256).
// ---------------------------------------------------------------------------
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const w = (rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3];
      const k = counts.get(w);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(w, 1);
      } else counts.set(w, k + 1);
    }
  }
  const colours = many
    ? null
    : [...counts.keys()].map((w) => ({
        r: (w >>> 24) & 255,
        g: (w >>> 16) & 255,
        b: (w >>> 8) & 255,
        a: w & 255,
        word: w,
        count: counts.get(w),
      }));
  return { opaque, grey, colours };
}

// The one fully transparent value the image may key by tRNS instead of an
// alpha channel: every non-opaque pixel is that exact value at alpha 0, and
// no opaque pixel shares the value. Null when there is none.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

// Order a palette's entries: transparent entries first (by alpha), then by
// the named rule. 'greedy' walks nearest-neighbour through colour space, so
// colours that sit next to each other in the image tend to get close indices
// and filter to small residuals.
function paletteOrder(colours, order) {
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  const transparent = colours
    .filter((c) => c.a !== 255)
    .sort((x, y) => x.a - y.a || x.word - y.word);
  const opaque = colours.filter((c) => c.a === 255);
  let rest;
  if (order === 'luminance') {
    rest = [...opaque].sort((x, y) => lum(x) - lum(y) || x.word - y.word);
  } else if (order === 'greedy') {
    rest = [];
    const remaining = [...opaque].sort((x, y) => y.count - x.count || x.word - y.word);
    if (remaining.length > 0) {
      let cur = remaining.shift();
      rest.push(cur);
      while (remaining.length > 0) {
        let bestIdx = 0;
        let bestD = Infinity;
        for (let i = 0; i < remaining.length; i++) {
          const c = remaining[i];
          const dr = c.r - cur.r;
          const dg = c.g - cur.g;
          const db = c.b - cur.b;
          const d = dr * dr + dg * dg + db * db - c.count * 0.001;
          if (d < bestD) {
            bestD = d;
            bestIdx = i;
          }
        }
        cur = remaining.splice(bestIdx, 1)[0];
        rest.push(cur);
      }
    }
  } else {
    rest = [...opaque].sort((x, y) => y.count - x.count || x.word - y.word);
  }
  return [...transparent, ...rest];
}

function paletteForm(rgba, colours, order) {
  const entries = paletteOrder(colours, order);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r;
    plte[i * 3 + 1] = c.g;
    plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const w = (rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3];
    indices[i] = index.get(w);
  }
  return { colourType: 3, bpp: 1, samples: indices, plte, trns };
}

// The candidate colour forms for an image, in the order they are tried.
// A palette (one byte a pixel) is tried whenever a non-grey image holds
// at most 256 colours; a grey image tries only its channel form, because
// a palette over grey values is the same stream plus a PLTE chunk. Keeping
// the form count low matters: every form costs a full filter search and a
// full deflate, and the sandbox allows 60 seconds for all eight images.
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null && !grey) {
    for (const order of ['count', 'luminance']) {
      forms.push(paletteForm(rgba, colours, order));
    }
    return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = ct === 0 ? 1 : ct === 2 ? 3 : ct === 4 ? 2 : 4;
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns });
  return forms;
}

// ---------------------------------------------------------------------------
// PNG row filters. filterRow writes one filtered row (no filter byte).
// ---------------------------------------------------------------------------
function filterRow(type, cur, prev, bpp, out) {
  const stride = cur.length;
  if (type === 0) {
    out.set(cur);
    return;
  }
  for (let x = 0; x < stride; x++) {
    const v = cur[x];
    const left = x >= bpp ? cur[x - bpp] : 0;
    const up = prev ? prev[x] : 0;
    const upLeft = prev && x >= bpp ? prev[x - bpp] : 0;
    let p;
    if (type === 1) p = v - left;
    else if (type === 2) p = v - up;
    else if (type === 3) p = v - ((left + up) >> 1);
    else p = v - paethPredictor(left, up, upLeft);
    out[x] = p & 255;
  }
}

function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const b = row[i];
    s += b < 128 ? b : 256 - b;
  }
  return s;
}

// One fixed filter over the whole image.
function fixedFiltered(samples, width, height, bpp, type) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const row = new Uint8Array(stride);
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    raw[y * (stride + 1)] = type;
    filterRow(type, cur, prev, bpp, row);
    raw.set(row, y * (stride + 1) + 1);
  }
  return raw;
}

// Per-row filter by the minimum-sum heuristic (PNG spec section 12.8).
function minsumFiltered(samples, width, height, bpp) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, () => new Uint8Array(stride));
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    let best = 0;
    let bestSum = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t]);
      const s = signedSum(trial[t]);
      if (s < bestSum) {
        bestSum = s;
        best = t;
      }
    }
    raw[y * (stride + 1)] = best;
    filterRow(best, cur, prev, bpp, raw.subarray(y * (stride + 1) + 1, (y + 1) * (stride + 1)));
  }
  return raw;
}

// Per-row filter by real deflate cost: each row's five trials are compressed
// with zlib at level 4 against the previous 32 KiB of already-chosen output
// as the dictionary, and the smallest is kept. This weighs matches, not
// just residual size, so flat rows stay unfiltered (their repeats compress
// to almost nothing) while detailed rows take Paeth or Sub.
const BRUTE_CONTEXT = 32768;
function bruteFiltered(samples, width, height, bpp) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, (_, t) => {
    const r = new Uint8Array(stride + 1);
    r[0] = t;
    return r;
  });
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      const cost = deflateSync(
        trial[t],
        before.length === 0
          ? { level: 4, memLevel: 9 }
          : { level: 4, memLevel: 9, dictionary: before },
      ).length;
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// Greedy strip search: the image is cut into horizontal strips; each strip
// takes one fixed filter for all its rows, chosen by the real deflate cost
// of the strip against the previous 32 KiB. A strip keeps one filter, so
// repeated rows inside a strip still match each other across rows, which a
// per-row choice would destroy.
const STRIP_ROWS = 32;
function stripFiltered(samples, width, height, bpp) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const stripBufs = Array.from({ length: 5 }, () => new Uint8Array(STRIP_ROWS * (stride + 1)));
  const row = new Uint8Array(stride);
  for (let y0 = 0; y0 < height; y0 += STRIP_ROWS) {
    const rows = Math.min(STRIP_ROWS, height - y0);
    const before = raw.subarray(Math.max(0, y0 * (stride + 1) - BRUTE_CONTEXT), y0 * (stride + 1));
    let bestS = 0;
    let bestCost = Infinity;
    for (let s = 0; s < 5; s++) {
      const buf = stripBufs[s];
      for (let y = y0; y < y0 + rows; y++) {
        const cur = samples.subarray(y * stride, (y + 1) * stride);
        const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
        const at = (y - y0) * (stride + 1);
        buf[at] = s;
        filterRow(s, cur, prev, bpp, row);
        buf.set(row, at + 1);
      }
      const seg = buf.subarray(0, rows * (stride + 1));
      const cost = deflateSync(
        seg,
        before.length === 0
          ? { level: 4, memLevel: 9 }
          : { level: 4, memLevel: 9, dictionary: before },
      ).length;
      if (cost < bestCost) {
        bestCost = cost;
        bestS = s;
      }
    }
    raw.set(stripBufs[bestS].subarray(0, rows * (stride + 1)), y0 * (stride + 1));
  }
  return raw;
}

// Build the candidate filterings for one form and return the one zlib at
// level 6 compresses smallest. (The winner is then re-compressed by the
// optimal-parse deflate below.)
function bestFiltered(samples, width, height, bpp) {
  const candidates = [];
  for (const f of [0, 2, 4]) candidates.push(fixedFiltered(samples, width, height, bpp, f));
  candidates.push(bruteFiltered(samples, width, height, bpp));
  candidates.push(stripFiltered(samples, width, height, bpp));
  let best = null;
  let bestSize = Infinity;
  for (const c of candidates) {
    const size = deflateSync(c, { level: 6 }).length;
    if (size < bestSize) {
      bestSize = size;
      best = c;
    }
  }
  return best;
}

// ---------------------------------------------------------------------------
// DEFLATE, optimal parse.
//
// The design: a hash-chain match finder keeps the best match in three
// distance classes (near <=64, mid <=2048, far anything), because a
// screenshot's long matches are usually far away (the previous row, at
// distance == the row stride) and must not be crowded out by near ones.
// A dynamic-programming parse then picks, for every position, the cheapest
// literal/match sequence under the Huffman costs of the codes the parse
// itself implies, iterating twice. Code lengths are built length-limited
// (max 15) with an exact Kraft repair, so the encoder never fails.
// ---------------------------------------------------------------------------
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

function litLenSym(len) {
  // The largest symbol whose base is <= len. Length 258 belongs to symbol
  // 285, not 284: symbol 284's range also reaches 258, so a first-match
  // scan lands on the wrong symbol and charges five phantom extra bits.
  let s = 0;
  while (s < 28 && LEN_BASE[s + 1] <= len) s++;
  return 257 + s;
}

function distSym(dist) {
  for (let s = 0; s < DIST_BASE.length; s++) {
    const max = DIST_BASE[s] + (1 << DIST_EXTRA[s]) - 1;
    if (dist <= max) return s;
  }
  return 29;
}

// Extra-bit counts and base values indexed by match length (3..258) and by
// match distance (1..32768), so the encoder never recomputes the symbol
// tables per match.
const LEN_XTRA = new Int8Array(259);
const LEN_BASE_OF = new Int16Array(259);
for (let l = 3; l <= 258; l++) {
  const s = litLenSym(l) - 257;
  LEN_XTRA[l] = LEN_EXTRA[s];
  LEN_BASE_OF[l] = LEN_BASE[s];
}
const DIST_XTRA = new Int8Array(32769);
const DIST_BASE_OF = new Int16Array(32769);
const DIST_SYM = new Int8Array(32769);
for (let d = 1; d <= 32768; d++) {
  const s = distSym(d);
  DIST_SYM[d] = s;
  DIST_XTRA[d] = DIST_EXTRA[s];
  DIST_BASE_OF[d] = DIST_BASE[s];
}
const LIT_SYM = new Int16Array(259);
for (let l = 3; l <= 258; l++) LIT_SYM[l] = litLenSym(l);

// Length-limited Huffman code lengths from frequencies, capped at maxBits.
// A binary heap builds the tree (ties break towards shallow depths); the
// depths are then capped, and any Kraft overflow is repaired by moving
// one leaf at a time from the deepest non-capped level down, which keeps
// the length multiset a valid prefix code. When the overflow is too large
// to repair that way, a balanced tree over the used symbols is used.
function huffLengths(freq, maxBits) {
  const n = freq.length;
  const lens = new Uint8Array(n);
  let nz = 0;
  let lastSym = -1;
  for (let i = 0; i < n; i++) {
    if (freq[i] > 0) {
      nz++;
      lastSym = i;
    }
  }
  if (nz === 0) return lens;
  if (nz === 1) {
    lens[lastSym] = 1;
    return lens;
  }
  const heap = [];
  const nodes = [];
  const less = (a, b) => a.f < b.f || (a.f === b.f && a.depth < b.depth);
  const push = (e) => {
    heap.push(e);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (!less(heap[i], heap[p])) break;
      const t = heap[p];
      heap[p] = heap[i];
      heap[i] = t;
      i = p;
    }
  };
  const pop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = 2 * i + 1;
        const r = l + 1;
        let m = i;
        if (l < heap.length && less(heap[l], heap[m])) m = l;
        if (r < heap.length && less(heap[r], heap[m])) m = r;
        if (m === i) break;
        const t = heap[m];
        heap[m] = heap[i];
        heap[i] = t;
        i = m;
      }
    }
    return top;
  };
  for (let i = 0; i < n; i++) if (freq[i] > 0) push({ f: freq[i], depth: 0, sym: i });
  while (heap.length < 2) push({ f: 0, depth: 0, sym: -1 });
  while (heap.length > 1) {
    const a = pop();
    const b = pop();
    const id = nodes.length;
    nodes.push({ l: a, r: b });
    push({ f: a.f + b.f, depth: Math.max(a.depth, b.depth) + 1, sym: -1000 - id });
  }
  const depth = new Uint8Array(n);
  const walk = (node, d) => {
    if (node.sym >= 0) {
      depth[node.sym] = d;
      return;
    }
    if (node.sym === -1) return;
    const nd = nodes[-1000 - node.sym];
    walk(nd.l, d + 1);
    walk(nd.r, d + 1);
  };
  walk(heap[0], 0);
  const bl = new Uint16Array(maxBits + 1);
  for (let i = 0; i < n; i++) {
    let d = depth[i];
    if (d > maxBits) d = maxBits;
    lens[i] = d;
    if (d > 0) bl[d]++;
  }
  let knum = 0;
  for (let b = 1; b <= maxBits; b++) knum += bl[b] * (1 << (maxBits - b));
  let need = knum - (1 << maxBits);
  const balanced = () => {
    const d = Math.floor(Math.log2(nz));
    const a = (1 << (d + 1)) - nz;
    const order = [...Array(n).keys()]
      .filter((i) => freq[i] > 0)
      .sort((x, y) => freq[y] - freq[x] || x - y);
    order.forEach((s, i) => {
      lens[s] = i < a ? d : d + 1;
    });
  };
  if (need > 0) {
    if (need > 5000 || bl[maxBits] === 0) {
      balanced();
      return lens;
    }
    let guard = 0;
    while (need > 0) {
      if (bl[maxBits] === 0) break;
      let bits = maxBits - 1;
      while (bits > 0 && bl[bits] === 0) bits--;
      if (bl[bits] === 0) break;
      bl[bits]--;
      bl[bits + 1] += 2;
      bl[maxBits]--;
      need--;
      if (++guard > 10000) break;
    }
    if (need > 0) {
      balanced();
      return lens;
    }
  }
  const order = [...Array(n).keys()]
    .filter((i) => freq[i] > 0)
    .sort((a, b) => freq[b] - freq[a] || a - b);
  let k = 0;
  for (let b = 1; b <= maxBits; b++) {
    for (let j = 0; j < bl[b]; j++) {
      if (k < order.length) lens[order[k++]] = b;
    }
  }
  for (let i = 0; i < n; i++) if (freq[i] === 0) lens[i] = 0;
  return lens;
}

// Canonical Huffman codes from lengths. The code values are the standard
// canonical assignment; the caller reverses them when writing, because
// DEFLATE packs Huffman codes most-significant bit first.
function canonCodes(lengths) {
  const n = lengths.length;
  const codes = new Uint16Array(n);
  const bl = new Uint16Array(16);
  for (let i = 0; i < n; i++) bl[lengths[i]]++;
  bl[0] = 0;
  const next = new Uint16Array(16);
  let code = 0;
  for (let b = 1; b < 16; b++) {
    code = (code + bl[b - 1]) << 1;
    next[b] = code;
  }
  for (let i = 0; i < n; i++) if (lengths[i]) codes[i] = next[lengths[i]]++;
  return codes;
}

// The fixed (static) Huffman code lengths DEFLATE defines, over the same
// 288-slot literal array the dynamic path uses (slots 286 and 287 are
// unused and stay zero).
const FIXED_LIT_LEN = new Uint8Array(288);
const FIXED_DIST_LEN = new Uint8Array(32);
for (let i = 0; i < 288; i++) FIXED_LIT_LEN[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
for (let i = 0; i < 32; i++) FIXED_DIST_LEN[i] = 5;

// A bit writer with a 32-bit accumulator, shared across blocks (DEFLATE
// blocks are not byte-aligned). `total` counts the bits written, so a
// block can be compared with an alternative encoding before it is kept.
// `write` packs multi-bit values least-significant-bit first (as DEFLATE
// requires for header fields and extra bits); `writeBitsRev` reverses a
// Huffman code first, because Huffman codes are packed most-significant
// bit first. `writeBytes` appends another writer's bit stream.
class BitWriter {
  constructor() {
    this.bytes = [];
    this.acc = 0;
    this.nBits = 0;
    this.total = 0;
  }
  write(value, count) {
    if (count === 0) return;
    this.total += count;
    this.acc |= (value & ((1 << count) - 1)) << this.nBits;
    this.nBits += count;
    while (this.nBits >= 8) {
      this.bytes.push(this.acc & 255);
      this.acc >>>= 8;
      this.nBits -= 8;
    }
  }
  writeBytes(bytes, bitLen) {
    const full = bitLen >> 3;
    for (let i = 0; i < full; i++) this.write(bytes[i], 8);
    const rem = bitLen & 7;
    if (rem) this.write(bytes[full] & ((1 << rem) - 1), rem);
  }
  writeBitsRev(code, len) {
    let c = 0;
    for (let i = 0; i < len; i++) c = (c << 1) | ((code >> i) & 1);
    this.write(c, len);
  }
  finish() {
    if (this.nBits > 0) {
      this.bytes.push(this.acc & 255);
      this.acc = 0;
      this.nBits = 0;
    }
    return new Uint8Array(this.bytes);
  }
}

// Match finding: for each position the best match in three distance
// classes. A hash table chains recent occurrences of the same 3 bytes;
// each class keeps its own best so a swarm of near repeats cannot hide a
// long far match. Row-stride distances (the same column in the previous
// rows) are checked directly when no good far match is known yet — the
// hash chain only keeps a few hundred recent occurrences, and a screenshot
// repeats whole rows. The previous position's long match is propagated
// forward, which is how a run of repeated rows is found cheaply.
function findMatches(data, maxChain, stride) {
  const n = data.length;
  const STRUCT = [];
  if (stride > 0) {
    for (let k = 1; k <= 3; k++) {
      const d = k * stride;
      if (d <= 32768) STRUCT.push(d);
    }
  }
  // Three distance classes per position: far (any), mid (<=2048), near
  // (<=64). Each keeps its own best, so a swarm of near repeats cannot
  // hide a long far match. Row-stride distances (the same column in the
  // previous rows) are checked directly when no good far match is known
  // yet. Distances and lengths are unsigned: a distance of 32768 must not
  // wrap.
  const lenA = new Uint16Array(n);
  const distA = new Uint16Array(n);
  const lenB = new Uint16Array(n);
  const distB = new Uint16Array(n);
  const lenC = new Uint16Array(n);
  const distC = new Uint16Array(n);
  const head = new Int32Array(32768).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const hash = (i) => {
    const v = (((data[i] << 16) ^ (data[i + 1] << 8) ^ data[i + 2]) * 2654435769) >>> 0;
    return (v >>> 17) & 32767;
  };
  let runDist = 0;
  let runLen = 0;
  for (let i = 0; i < n; i++) {
    if (i + 2 >= n) break;
    let skipChain = false;
    // Propagate the previous position's match one step forward, verified
    // by re-extending it: a match of length L at (i, d) is a match of
    // length at least L-1 at (i+1, d), and re-extending keeps a long run
    // at its capped length instead of letting it decay.
    if (runLen > 1) {
      const d = runDist;
      if (d > 0 && data[i] === data[i - d]) {
        let l = runLen - 1;
        const maxL = Math.min(258, n - i);
        while (l < maxL && data[i + l] === data[i - d + l]) l++;
        if (l >= 3) {
          lenA[i] = l;
          distA[i] = d;
          if (d <= 2048) {
            lenB[i] = l;
            distB[i] = d;
          }
          if (d <= 64) {
            lenC[i] = l;
            distC[i] = d;
          }
        }
        runLen = l;
        runDist = d;
        if (l >= 96 && d <= 64) skipChain = true;
      } else {
        runLen = 0;
      }
    }
    if (!skipChain) {
      const h = hash(i);
      let cur = head[h];
      let bestFar = 0;
      let bdFar = 0;
      let bestMid = 0;
      let bdMid = 0;
      let bestNear = 0;
      let bdNear = 0;
      if (lenA[i] >= 3) {
        bestFar = lenA[i];
        bdFar = distA[i];
        if (distA[i] <= 2048) {
          bestMid = lenA[i];
          bdMid = distA[i];
        }
        if (distA[i] <= 64) {
          bestNear = lenA[i];
          bdNear = distA[i];
        }
      }
      let cnt = 0;
      const maxL = Math.min(258, n - i);
      while (cur !== -1 && cnt < maxChain) {
        const d = i - cur;
        if (d > 32768) break;
        // Examine this candidate if it can improve any bucket.
        let need = false;
        if (bestFar < maxL && data[cur + bestFar] === data[i + bestFar]) need = true;
        else if (d <= 2048 && bestMid < maxL && data[cur + bestMid] === data[i + bestMid]) need = true;
        else if (d <= 64 && bestNear < maxL && data[cur + bestNear] === data[i + bestNear]) need = true;
        if (need) {
          let l = 0;
          while (l < maxL && data[cur + l] === data[i + l]) l++;
          if (l > bestFar) {
            bestFar = l;
            bdFar = d;
          }
          if (d <= 2048 && l > bestMid) {
            bestMid = l;
            bdMid = d;
          }
          if (d <= 64 && l > bestNear) {
            bestNear = l;
            bdNear = d;
          }
          if (bestFar >= maxL && bestMid >= maxL && bestNear >= maxL) break;
        }
        cur = prev[cur];
        cnt++;
      }
      // Structural distances (previous rows, same column): only when no
      // good far match is known yet, since propagation already carries a
      // good structural match forward.
      if (bestFar < 64) {
        for (let si = 0; si < STRUCT.length; si++) {
          const d = STRUCT[si];
          if (i < d) continue;
          let best = bestFar;
          if (d <= 64) best = Math.max(bestFar, bestNear);
          else if (d <= 2048) best = Math.max(bestFar, bestMid);
          if (best >= maxL) continue;
          if (data[i + best] !== data[i - d + best]) continue;
          let l = 0;
          const maxL2 = Math.min(258, n - i);
          while (l < maxL2 && data[i + l] === data[i - d + l]) l++;
          if (l > bestFar) {
            bestFar = l;
            bdFar = d;
          }
          if (d <= 2048 && l > bestMid) {
            bestMid = l;
            bdMid = d;
          }
          if (d <= 64 && l > bestNear) {
            bestNear = l;
            bdNear = d;
          }
        }
      }
      if (bestFar >= 3) {
        lenA[i] = bestFar;
        distA[i] = bdFar;
      }
      if (bestMid >= 3) {
        lenB[i] = bestMid;
        distB[i] = bdMid;
      }
      if (bestNear >= 3) {
        lenC[i] = bestNear;
        distC[i] = bdNear;
      }
      runLen = bestFar >= 3 ? bestFar : 0;
      runDist = bdFar;
      prev[i] = head[h];
      head[h] = i;
    } else {
      const h = hash(i);
      prev[i] = head[h];
      head[h] = i;
    }
  }
  return { lenA, distA, lenB, distB, lenC, distC };
}

// The optimal parse. Boundaries are the length-symbol range ends, which
// covers every distinct cost without a candidate per length. The cost of
// each candidate is its bit length under the current code lengths (a
// literal costs its literal code; a match costs its length code plus its
// extra bits plus its distance code plus its extra bits).
function dpParse(data, m, litLen, distLen) {
  const n = data.length;
  const INF = 1 << 28;
  const dp = new Int32Array(n + 1).fill(INF);
  dp[0] = 0;
  const prev = new Int32Array(n + 1);
  prev[0] = -1;
  const prevDist = new Int32Array(n + 1);
  // Cost of a match of a given length symbol / distance symbol, and of a
  // match of an exact length, under the current code lengths.
  const lc = new Int32Array(29);
  for (let s = 0; s < 29; s++) lc[s] = litLen[257 + s] + LEN_EXTRA[s];
  const dc = new Int32Array(30);
  for (let s = 0; s < 30; s++) dc[s] = distLen[s] + DIST_EXTRA[s];
  const mlc = new Int32Array(259);
  for (let l = 3; l <= 258; l++) mlc[l] = lc[LIT_SYM[l] - 257];
  const { lenA, distA, lenB, distB, lenC, distC } = m;
  const BOUND = [3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 22, 26, 30, 34, 42, 50, 58, 66, 82, 98, 114, 130, 162, 194, 226, 257, 258];
  for (let i = 0; i < n; i++) {
    const base = dp[i];
    if (base >= INF) continue;
    const litC = base + litLen[data[i]];
    if (litC < dp[i + 1]) {
      dp[i + 1] = litC;
      prev[i + 1] = i;
      prevDist[i + 1] = 0;
    }
    // Up to three candidates (far / mid / near), deduplicated when a
    // later one is the same distance and no longer than an earlier one.
    for (let c = 0; c < 3; c++) {
      let L;
      let D;
      if (c === 0) {
        L = lenA[i];
        D = distA[i];
      } else if (c === 1) {
        L = lenB[i];
        D = distB[i];
      } else {
        L = lenC[i];
        D = distC[i];
      }
      if (L < 3) continue;
      if (c === 1 && D === distA[i] && L <= lenA[i]) continue;
      if (c === 2 && ((D === distA[i] && L <= lenA[i]) || (D === distB[i] && L <= lenB[i]))) continue;
      const bc = base + dc[DIST_SYM[D]];
      for (let bi = 0; bi < BOUND.length; bi++) {
        const b = BOUND[bi];
        if (b > L) break;
        const cc = bc + mlc[b];
        if (cc < dp[i + b]) {
          dp[i + b] = cc;
          prev[i + b] = i;
          prevDist[i + b] = D;
        }
      }
      // The exact length, when it is not itself a boundary.
      if (L !== 258 && BOUND.indexOf(L) === -1) {
        const cc = bc + mlc[L];
        if (cc < dp[i + L]) {
          dp[i + L] = cc;
          prev[i + L] = i;
          prevDist[i + L] = D;
        }
      }
    }
  }
  return { dp, prev, prevDist };
}

function pathSymbols(data, prev, prevDist) {
  const ops = [];
  let i = data.length;
  while (i > 0) {
    const p = prev[i];
    if (p < 0) throw new Error('dp break');
    const L = i - p;
    if (L === 1) ops.push({ lit: data[p] });
    else ops.push({ len: L, dist: prevDist[i] });
    i = p;
  }
  ops.reverse();
  return ops;
}

function freqsOf(ops) {
  // 288 literal/length slots: the two trailing slots (286, 287) are never
  // used and stay zero, which is what makes the header's highest-code
  // scan land on a real symbol.
  const lf = new Uint32Array(288);
  const df = new Uint32Array(30);
  for (const op of ops) {
    if (op.lit !== undefined) lf[op.lit]++;
    else {
      lf[LIT_SYM[op.len]]++;
      df[DIST_SYM[op.dist]]++;
    }
  }
  lf[256] = 1;
  return { lf, df };
}

// Encode one block. The literal and distance code lengths are written
// with a code-length alphabet that itself is Huffman coded; runs of zeros
// use 17/18 and runs of equal lengths use 16. The block is written
// dynamically when that is smaller than the fixed (static) encoding, and
// statically otherwise.
function encodeBlock(ops, writer, isLast) {
  const { lf, df } = freqsOf(ops);
  const litLen = huffLengths(lf, 15);
  const distLen = huffLengths(df, 15);
  if (litLen[256] === 0) litLen[256] = 1;
  if (!distLen.some((x) => x)) distLen[0] = 1;
  let maxLit = 287;
  while (maxLit > 256 && litLen[maxLit] === 0) maxLit--;
  let maxDist = 29;
  while (maxDist > 0 && distLen[maxDist] === 0) maxDist--;
  const staticLen = FIXED_LIT_LEN;
  const staticDistLen = FIXED_DIST_LEN;
  const dynBody = (() => {
    let bits = 0;
    for (const op of ops) {
      if (op.lit !== undefined) bits += litLen[op.lit];
      else {
        bits += litLen[litLenSym(op.len)] + LEN_XTRA[op.len] + distLen[distSym(op.dist)] + DIST_XTRA[op.dist];
      }
    }
    bits += litLen[256];
    return bits;
  })();
  let staticSize = 0;
  for (const op of ops) {
    if (op.lit !== undefined) staticSize += staticLen[op.lit];
    else {
      staticSize += staticLen[litLenSym(op.len)] + LEN_XTRA[op.len] + 5 + DIST_XTRA[op.dist];
    }
  }
  staticSize += 7;
  // Build the code-length sequence first, so the dynamic choice is charged
  // the header it really costs (fields + code-length codes + tokens).
  const combined = [...litLen.slice(0, maxLit + 1), ...distLen.slice(0, maxDist + 1)];
  const clTokens = [];
  {
    let p = 0;
    while (p < combined.length) {
      const v = combined[p];
      if (v === 0) {
        let run = 0;
        while (p + run < combined.length && combined[p + run] === 0) run++;
        while (run >= 11) {
          const use = Math.min(run, 138);
          clTokens.push([18, use]);
          run -= use;
          p += use;
        }
        while (run >= 3) {
          const use = Math.min(run, 10);
          clTokens.push([17, use]);
          run -= use;
          p += use;
        }
        while (run > 0) {
          clTokens.push([0, 1]);
          run--;
          p++;
        }
      } else {
        let run = 1;
        while (p + run < combined.length && combined[p + run] === v) run++;
        clTokens.push([v, 1]);
        p++;
        run--;
        while (run >= 3) {
          const use = Math.min(run, 6);
          clTokens.push([16, use]);
          run -= use;
          p += use;
        }
        while (run > 0) {
          clTokens.push([v, 1]);
          run--;
          p++;
        }
      }
    }
  }
  const clf = new Uint32Array(19);
  for (const [t] of clTokens) clf[t]++;
  const clLen = huffLengths(clf, 7);
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  let headerBits = 14 + 3 * hclen;
  for (const [t, run] of clTokens) {
    headerBits += clLen[t];
    if (t === 16) headerBits += 2;
    else if (t === 17) headerBits += 3;
    else if (t === 18) headerBits += 7;
  }
  const useDynamic = dynBody + headerBits < staticSize;
  if (!useDynamic) {
    writer.write(isLast ? 1 : 0, 1);
    writer.write(1, 2);
    const lc = canonCodes(staticLen);
    const dc = canonCodes(staticDistLen);
    for (const op of ops) {
      if (op.lit !== undefined) {
        writer.writeBitsRev(lc[op.lit], staticLen[op.lit]);
      } else {
        const ls = LIT_SYM[op.len];
        writer.writeBitsRev(lc[ls], staticLen[ls]);
        if (LEN_XTRA[op.len]) writer.write(op.len - LEN_BASE_OF[op.len], LEN_XTRA[op.len]);
        const ds = DIST_SYM[op.dist];
        writer.writeBitsRev(dc[ds], 5);
        if (DIST_XTRA[op.dist]) writer.write(op.dist - DIST_BASE_OF[op.dist], DIST_XTRA[op.dist]);
      }
    }
    writer.writeBitsRev(lc[256], 7);
    return;
  }
  writer.write(isLast ? 1 : 0, 1);
  writer.write(2, 2);
  writer.write(maxLit - 256, 5);
  writer.write(maxDist, 5);
  writer.write(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) writer.write(clLen[CL_ORDER[i]], 3);
  const clc = canonCodes(clLen);
  for (const [t, run] of clTokens) {
    writer.writeBitsRev(clc[t], clLen[t]);
    if (t === 16) writer.write(run - 3, 2);
    else if (t === 17) writer.write(run - 3, 3);
    else if (t === 18) writer.write(run - 11, 7);
  }
  const lc = canonCodes(litLen);
  const dc = canonCodes(distLen);
  for (const op of ops) {
    if (op.lit !== undefined) {
      writer.writeBitsRev(lc[op.lit], litLen[op.lit]);
    } else {
      const ls = LIT_SYM[op.len];
      writer.writeBitsRev(lc[ls], litLen[ls]);
      if (LEN_XTRA[op.len]) writer.write(op.len - LEN_BASE_OF[op.len], LEN_XTRA[op.len]);
      const ds = DIST_SYM[op.dist];
      writer.writeBitsRev(dc[ds], distLen[ds]);
      if (DIST_XTRA[op.dist]) writer.write(op.dist - DIST_BASE_OF[op.dist], DIST_XTRA[op.dist]);
    }
  }
  writer.writeBitsRev(lc[256], litLen[256]);
}

// The whole DEFLATE stream for one filtered stream: split into blocks,
// find matches, parse optimally twice (the second parse uses the code
// lengths implied by the first), and emit dynamic blocks. The last block
// is marked final.
function deflateOptimal(data, stride) {
  const BLOCK = 1000000;
  const MAX_CHAIN = 64;
  const writer = new BitWriter();
  let pos = 0;
  while (pos < data.length) {
    const block = data.subarray(pos, Math.min(pos + BLOCK, data.length));
    const isLast = pos + BLOCK >= data.length;
    const m = findMatches(block, MAX_CHAIN, stride);
    // First parse under the fixed Huffman costs; rebuild the code lengths
    // from its frequencies; parse again under those costs.
    let { prev, prevDist } = dpParse(block, m, FIXED_LIT_LEN, FIXED_DIST_LEN);
    let ops = pathSymbols(block, prev, prevDist);
    let { lf, df } = freqsOf(ops);
    let litLen = huffLengths(lf, 15);
    let distLen = huffLengths(df, 15);
    if (litLen[256] === 0) litLen[256] = 1;
    const parsed = dpParse(block, m, litLen, distLen);
    ops = pathSymbols(block, parsed.prev, parsed.prevDist);
    encodeBlock(ops, writer, isLast);
    pos += block.length;
  }
  const body = writer.finish();
  const adler = adler32(data);
  const out = new Uint8Array(2 + body.length + 4);
  out[0] = 0x78;
  out[1] = 0xda;
  out.set(body, 2);
  out.set(
    new Uint8Array([(adler >>> 24) & 255, (adler >>> 16) & 255, (adler >>> 8) & 255, adler & 255]),
    2 + body.length,
  );
  return out;
}

function adler32(data) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < data.length; i++) {
    a = (a + data[i]) % 65521;
    b = (b + a) % 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------------------------------------------------------------------------
// PNG encoding and the per-image pipeline.
// ---------------------------------------------------------------------------
function encodePng(width, height, form, filtered, zlibStream) {
  const ihdr = new Uint8Array(13);
  ihdr.set(u32be(width), 0);
  ihdr.set(u32be(height), 4);
  ihdr[8] = 8;
  ihdr[9] = form.colourType;
  ihdr[10] = 0;
  ihdr[11] = 0;
  ihdr[12] = 0;
  const parts = [chunk('IHDR', ihdr)];
  if (form.plte) parts.push(chunk('PLTE', form.plte));
  if (form.trns) parts.push(chunk('tRNS', form.trns));
  parts.push(chunk('IDAT', zlibStream));
  parts.push(chunk('IEND', new Uint8Array(0)));
  const total = 8 + parts.reduce((a, p) => a + p.length, 0);
  const out = new Uint8Array(total);
  out.set([137, 80, 78, 71, 13, 10, 26, 10], 0);
  let at = 8;
  for (const p of parts) {
    out.set(p, at);
    at += p.length;
  }
  return out;
}

// Compress one image: try every colour form, keep the smallest PNG.
function compressImage(inputPath, outputPath) {
  const { width, height, rgba } = decodePng(new Uint8Array(readFileSync(inputPath)));
  const forms = formsOf(rgba);
  const strideOf = (bpp) => width * bpp + 1;
  let bestPng = null;
  for (const form of forms) {
    const filtered = bestFiltered(form.samples, width, height, form.bpp);
    const zlibStream = deflateOptimal(filtered, strideOf(form.bpp));
    const png = encodePng(width, height, form, filtered, zlibStream);
    if (bestPng === null || png.length < bestPng.length) bestPng = png;
  }
  writeFileSync(outputPath, bestPng);
  return bestPng.length;
}

function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  const ids = readdirSync(inputDir)
    .filter((d) => /^i\d+$/.test(d))
    .sort();
  for (const id of ids) {
    mkdirSync(join(outputDir, id), { recursive: true });
    const bytes = compressImage(join(inputDir, id, 'image.png'), join(outputDir, id, 'image.png'));
    console.error(id, bytes);
  }
}

main();
