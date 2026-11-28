// png-squeeze-01 v2 — lossless PNG squeeze bot (handle ajx).
//
// Reads each 1280x720 RGBA screenshot from MAKEFUN_INPUT_DIR/<id>/image.png
// and writes the smallest exact PNG it can to MAKEFUN_OUTPUT_DIR/<id>/image.png.
// Lossless in every channel of every pixel, including the colour of fully
// transparent pixels. Only Node built-ins, no network, no clock, no
// randomness: the same input always produces the same bytes.
//
// Pipeline per instance:
//   1. decode the input PNG to RGBA (all five filters, every colour type);
//   2. survey the pixels and build every lossless colour form the image
//      admits (palette with two orderings, grey / grey+alpha, RGB / RGBA,
//      and the single-transparent-value tRNS key form);
//   3. filter every form four ways over: a first pass gathers the byte
//      frequencies of a Paeth-filtered stream, a second pass picks, per
//      row, the filter whose bytes cost fewest bits under that model, the
//      filter with the smallest signed sum, the filter with the fewest
//      distinct neighbouring byte pairs, and the filter brute force finds
//      cheapest by actually compressing the row with zlib after the 32 KiB
//      before it; fixed filters are screened too, all at zlib level 6,
//      and the smallest wins;
//   4. re-encode the winning filtered stream with an optimal-parsing
//      deflate (hash chains + dynamic-programming parse, four rounds so each
//      later parse's bit costs come from the previous parse's own tokens,
//      the token stream split where its statistics change so each segment
//      gets its own Huffman trees, dynamic Huffman blocks, fixed-Huffman
//      and stored fallbacks), keeping whichever stream is smaller versus
//      zlib 9;
//   5. assemble the PNG with only IHDR / PLTE / tRNS / IDAT / IEND, bit
//      depth 8, non-interlaced, correct CRCs, then decode it back and compare
//      every pixel before finishing.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync } from 'node:zlib';

const W = 1280;
const H = 720;
const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Tunables (fixed constants, never read from the clock or environment):
// how many filtered bytes go into one deflate block, how many
// optimal-parse rounds run per block, and how far each hash chain is walked.
// Four parse rounds: the cost model keeps converging past three (measured
// -4.5 KiB over three rounds on the practice set for about +5 s), but the
// fifth and sixth rounds buy only ~1 KiB each while the whole set must fit
// one 60 s wall on a single CPU, so four is where the time is spent. The
// extra rounds are paid for by the faster filter screening below.
const BLOCK_BYTES = 262144;
const PARSE_ROUNDS = 4;
// How far each hash chain is walked in the single match search per block.
const MATCH_CHAIN = 128;

// ---------------------------------------------------------------------------
// Checksums: CRC-32 for PNG chunks, Adler-32 for the zlib wrapper.
// ---------------------------------------------------------------------------
const CRC_TAB = new Int32Array(256);
for (let i = 0; i < 256; i++) {
  let c = i;
  for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
  CRC_TAB[i] = c;
}

function crcOf(buf, from, to) {
  let c = -1;
  for (let i = from; i < to; i++) c = CRC_TAB[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function adlerOf(buf) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < buf.length;) {
    const end = Math.min(buf.length, i + 5552);
    for (; i < end; i++) {
      a += buf[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------------------------------------------------------------------------
// PNG container assembly.
// ---------------------------------------------------------------------------
const MAGIC = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

function assemble(chunks) {
  let total = MAGIC.length;
  for (const [, data] of chunks) total += 12 + data.length;
  const out = new Uint8Array(total);
  const view = new DataView(out.buffer);
  out.set(MAGIC, 0);
  let at = MAGIC.length;
  for (const [name, data] of chunks) {
    view.setUint32(at, data.length);
    out[at + 4] = name.charCodeAt(0);
    out[at + 5] = name.charCodeAt(1);
    out[at + 6] = name.charCodeAt(2);
    out[at + 7] = name.charCodeAt(3);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crcOf(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function headerChunk(width, height, colourType) {
  const d = new Uint8Array(13);
  new DataView(d.buffer).setUint32(0, width);
  new DataView(d.buffer).setUint32(4, height);
  d[8] = 8; // bit depth
  d[9] = colourType;
  d[10] = 0; // compression
  d[11] = 0; // filter method
  d[12] = 0; // non-interlaced
  return d;
}

// ---------------------------------------------------------------------------
// PNG decoding to RGBA.
// ---------------------------------------------------------------------------
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

function readPng(bytes) {
  if (bytes.length < 8) throw new Error('short file');
  for (let i = 0; i < 8; i++) if (bytes[i] !== MAGIC[i]) throw new Error('bad signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let head = null;
  let plte = null;
  let trns = null;
  const idat = [];
  let done = false;
  while (at < bytes.length) {
    if (done) throw new Error('data after IEND');
    if (at + 12 > bytes.length) throw new Error('truncated chunk header');
    const len = view.getUint32(at);
    if (at + 12 + len > bytes.length) throw new Error('chunk overruns file');
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crcOf(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) {
      throw new Error(`bad CRC in ${type}`);
    }
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      if (head) throw new Error('two IHDR');
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      head = { w: dv.getUint32(0), h: dv.getUint32(4), depth: data[8], ct: data[9], interlace: data[12] };
      if (head.depth !== 8 || head.interlace !== 0) throw new Error('bad depth/interlace');
      if (!(head.ct in CHANS)) throw new Error('bad colour type');
    } else if (type === 'PLTE') {
      if (head.ct !== 3 || len === 0 || len % 3 !== 0) throw new Error('bad PLTE');
      plte = data;
    } else if (type === 'tRNS') {
      trns = data;
    } else if (type === 'IDAT') {
      idat.push(data);
    } else if (type === 'IEND') {
      if (len !== 0) throw new Error('bad IEND');
      done = true;
    } else {
      throw new Error(`forbidden chunk ${type}`);
    }
  }
  if (!done || !head || idat.length === 0) throw new Error('incomplete PNG');
  const { w, h, ct } = head;
  const bpp = CHANS[ct];
  const stride = w * bpp;
  const want = h * (stride + 1);
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: want + 1 });
  if (raw.length !== want) throw new Error('IDAT inflates to wrong size');
  const samples = new Uint8Array(h * stride);
  for (let y = 0; y < h; y++) {
    const ft = raw[y * (stride + 1)];
    if (ft > 4) throw new Error(`bad filter ${ft} on row ${y}`);
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const up = o - stride;
    if (ft === 0) {
      samples.set(raw.subarray(src, src + stride), o);
    } else if (ft === 1) {
      for (let i = 0; i < stride; i++) {
        samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
      }
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) {
        samples[o + i] = raw[src + i] + (y > 0 ? samples[up + i] : 0);
      }
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) {
        const left = i >= bpp ? samples[o + i - bpp] : 0;
        const above = y > 0 ? samples[up + i] : 0;
        samples[o + i] = raw[src + i] + ((left + above) >> 1);
      }
    } else {
      for (let i = 0; i < stride; i++) {
        const left = i >= bpp ? samples[o + i - bpp] : 0;
        const above = y > 0 ? samples[up + i] : 0;
        const upLeft = y > 0 && i >= bpp ? samples[up + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(left, above, upLeft);
      }
    }
  }
  const n = w * h;
  const rgba = new Uint8Array(n * 4);
  if (ct === 6) {
    rgba.set(samples);
  } else if (ct === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      const v = (samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2];
      rgba[d + 3] = v === key ? 0 : 255;
    }
  } else if (ct === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (ct === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = plte.length / 3;
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) throw new Error('palette index out of range');
      rgba[d] = plte[e * 3];
      rgba[d + 1] = plte[e * 3 + 1];
      rgba[d + 2] = plte[e * 3 + 2];
      rgba[d + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
  }
  return { w, h, rgba };
}

// ---------------------------------------------------------------------------
// Image survey: opacity, greyness, and the exact colour census (up to 256).
// A colour is one 32-bit word, so a fully transparent pixel keeps its RGB.
// ---------------------------------------------------------------------------
function survey(rgba) {
  const n = rgba.length >>> 2;
  const words = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true;
  let grey = true;
  const tally = new Map();
  let overflow = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!overflow) {
      const w = words[i];
      const k = tally.get(w);
      if (k === undefined) {
        if (tally.size === 256) overflow = true;
        else tally.set(w, 1);
      } else tally.set(w, k + 1);
    }
  }
  let colours = null;
  if (!overflow) {
    colours = [...tally.entries()].map(([word, count]) => {
      const b = new Uint8Array(Uint32Array.of(word).buffer);
      return { word, count, r: b[0], g: b[1], b: b[2], a: b[3] };
    });
  }
  return { opaque, grey, colours };
}

// The one transparent value an image can key by tRNS instead of carrying
// an alpha channel: every non-opaque pixel is that exact value at alpha 0,
// and no opaque pixel shares the value. Null when there is none.
function keyColour(rgba, grey) {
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

// Channel samples of an image in colour type ct (0, 2, 4 or 6).
function toSamples(rgba, ct) {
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

// Luminance of a colour, for ordering palette entries.
function luminance(c) {
  return 299 * c.r + 587 * c.g + 114 * c.b;
}

// A palette form. `mode` picks the entry order: 'frequent' puts the most
// used colours first (transparent entries first so tRNS stays short);
// 'nearest' walks the colour space greedily from the most frequent colour
// to its nearest unused neighbour, so colours that sit next to each other
// on screen get neighbouring indices and the Sub filter leaves small
// residuals between them.
function paletteForm(rgba, colours, mode) {
  let entries;
  if (mode === 'nearest') {
    const rest = [...colours].sort((x, y) => y.count - x.count || x.word - y.word);
    const used = new Set();
    entries = [];
    let cur = rest[0];
    used.add(cur.word);
    entries.push(cur);
    while (entries.length < rest.length) {
      let best = null;
      let bestD = Infinity;
      for (const c of rest) {
        if (used.has(c.word)) continue;
        const dr = c.r - cur.r;
        const dg = c.g - cur.g;
        const db = c.b - cur.b;
        const da = (c.a - cur.a) * 2;
        const d = dr * dr + dg * dg + db * db + da * da - c.count * 0.002;
        if (d < bestD) {
          bestD = d;
          best = c;
        }
      }
      used.add(best.word);
      entries.push(best);
      cur = best;
    }
    // Transparent entries still go first: a short tRNS beats a tidy walk.
    entries.sort((x, y) => (x.a === 255 ? 1 : 0) - (y.a === 255 ? 1 : 0) || x.a - y.a);
  } else {
    entries = [...colours].sort((x, y) => {
      const ta = x.a === 255 ? 1 : 0;
      const tb = y.a === 255 ? 1 : 0;
      if (ta !== tb) return ta - tb;
      if (ta === 0 && x.a !== y.a) return x.a - y.a;
      return y.count - x.count || x.word - y.word;
    });
  }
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
  const words = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(words[i]);
  return { ct: 3, bpp: 1, samples: indices, plte, trns };
}

// Every lossless form an image admits. A palette image is never also tried
// as RGB/RGBA: a palette holds it in a third of the bytes or less, so the
// channel forms cannot win — except grey palette images, which are also
// tried as grey so the cheaper of the two wins.
function candidateForms(rgba) {
  const { opaque, grey, colours } = survey(rgba);
  const forms = [];
  if (colours !== null) {
    // A palette form on a grey image pays a PLTE of three bytes per colour
    // and buys nothing over the grey channel form (both are one byte a
    // pixel); on the practice grey images the palette form loses by
    // 500-4000 bytes, so once the PLTE alone (3 x colours) exceeds what any
    // palette ordering could plausibly recover, skip both palette forms
    // and screen only the grey channel form. Small palettes (<= 64) are
    // kept: a short PLTE can still win when the index ordering filters
    // better than the grey values themselves.
    if (!(grey && colours.length > 64)) {
      forms.push(paletteForm(rgba, colours, 'frequent'));
      forms.push(paletteForm(rgba, colours, 'nearest'));
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : keyColour(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  forms.push({ ct, bpp: { 0: 1, 2: 3, 4: 2, 6: 4 }[ct], samples: toSamples(rgba, ct), plte: null, trns });
  return forms;
}

// ---------------------------------------------------------------------------
// Row filters. filterInto writes one filtered row (without its filter byte).
// ---------------------------------------------------------------------------
function filterInto(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) {
    out.set(cur);
  } else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

// Estimated bit cost of a filtered row under a byte model: sum over bytes
// of -log2(model[byte]).
function bitCostOf(row, model) {
  let s = 0;
  for (let i = 0; i < row.length; i++) s += model[row[i]];
  return s;
}

// Sum of absolute values of a filtered row read as signed bytes.
function absSumOf(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// One fixed filter for every row of the image.
function filterFixed(samples, width, height, bpp, type) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    raw[at] = type;
    filterInto(type, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
  }
  return raw;
}

// How many distinct pairs of neighbouring bytes a filtered row holds.
// Few distinct pairs means the row's bytes repeat in short patterns a
// deflate match search can reuse, so the filter with the fewest pairs is
// often the cheapest even when its byte entropy is not the lowest.
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

// Brute-force filter search, in the manner of the reference screen: for
// each row, all five filters are compressed with zlib at level 4 after
// the 32 KiB already written before the row (as the dictionary), and the
// smallest wins. It measures the real deflate cost instead of a byte
// model, so it catches rows where the entropy model misranks the filters.
const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

// Two-pass adaptive filtering. Pass one filters the whole image with Paeth
// and counts how often each filtered byte value occurs, giving a byte
// model of what this image's filtered bytes look like. Pass two computes
// all five filtered variants of each row and keeps, per row, the one whose
// bytes cost fewest bits under that model — the choice a deflate stream
// would charge for. A minimum-sum variant, a fewest-pairs variant and a
// brute-force variant are built in the same pass. Brute force is skipped
// for palette forms: their one-byte indices are already served well by the
// byte model, and on the practice set the brute variant never wins a
// palette form while costing most of the filter time.
function filterTwoPass(samples, width, height, bpp, doBrute) {
  const stride = width * bpp;
  const freq = new Float64Array(256);
  const scratch = new Uint8Array(stride);
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    filterInto(4, cur, prev, bpp, scratch);
    for (let i = 0; i < stride; i++) freq[scratch[i]]++;
  }
  const total = height * stride;
  const model = new Float64Array(256);
  for (let v = 0; v < 256; v++) {
    model[v] = freq[v] > 0 ? Math.max(0.5, -Math.log2(freq[v] / total)) : 12;
  }
  const byCost = new Uint8Array(height * (stride + 1));
  const bySum = new Uint8Array(height * (stride + 1));
  const byPairs = new Uint8Array(height * (stride + 1));
  const byBrute = new Uint8Array(height * (stride + 1));
  const trials = Array.from({ length: 5 }, () => new Uint8Array(stride));
  const seen = new Uint32Array(65536);
  const probe = new Uint8Array(stride + 1);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    let bestCost = Infinity;
    let bestSum = Infinity;
    let bestPairs = Infinity;
    let bestBrute = Infinity;
    let typeCost = 0;
    let typeSum = 0;
    let typePairs = 0;
    let typeBrute = 0;
    for (let t = 0; t < 5; t++) {
      filterInto(t, cur, prev, bpp, trials[t]);
      const c = bitCostOf(trials[t], model);
      if (c < bestCost) {
        bestCost = c;
        typeCost = t;
      }
      const m = absSumOf(trials[t]);
      if (m < bestSum) {
        bestSum = m;
        typeSum = t;
      }
      const p = pairsOf(trials[t], seen, ++stamp);
      if (p < bestPairs) {
        bestPairs = p;
        typePairs = t;
      }
      probe[0] = t;
      probe.set(trials[t], 1);
      if (doBrute) {
        const dict = byBrute.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
        const z = deflateSync(probe, dict.length === 0 ? { level: BRUTE_LEVEL, memLevel: 9 } : { level: BRUTE_LEVEL, memLevel: 9, dictionary: dict });
        if (z.length < bestBrute) {
          bestBrute = z.length;
          typeBrute = t;
        }
      }
    }
    byCost[at] = typeCost;
    byCost.set(trials[typeCost], at + 1);
    bySum[at] = typeSum;
    bySum.set(trials[typeSum], at + 1);
    byPairs[at] = typePairs;
    byPairs.set(trials[typePairs], at + 1);
    if (doBrute) {
      byBrute[at] = typeBrute;
      byBrute.set(trials[typeBrute], at + 1);
    }
  }
  return { byCost, bySum, byPairs, byBrute: doBrute ? byBrute : null };
}

// ---------------------------------------------------------------------------
// Deflate (RFC 1951), optimal-parsing, in the manner of zopfli.
// ---------------------------------------------------------------------------
// Length and distance code tables, from the spec.
const LB = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LE = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DB = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DE = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

// Length symbol + extra bits for every match length 3..258.
const LSYM = new Uint16Array(259);
const LEXT = new Uint8Array(259);
for (let l = 3; l <= 258; l++) {
  let s = 28;
  while (s > 0 && LB[s] > l) s--;
  LSYM[l] = 257 + s;
  LEXT[l] = LE[s];
}
// Distance symbol + extra bits for every distance 1..32768.
const DSYM = new Uint8Array(32769);
const DEXT = new Uint8Array(32769);
for (let d = 1; d <= 32768; d++) {
  let s = 29;
  while (s > 0 && DB[s] > d) s--;
  DSYM[d] = s;
  DEXT[d] = DE[s];
}
// Lengths where the length symbol changes: the only lengths an optimal
// parse ever needs to try for one match, besides its longest.
const LSTEPS = [];
for (let l = 3; l <= 258; l++) if (l === 3 || LSYM[l] !== LSYM[l - 1]) LSTEPS.push(l);

const HBITS = 15;
const HSIZE = 1 << HBITS;
const HMASK = HSIZE - 1;

function hashAt(data, p) {
  // Four bytes, not three: a four-byte hash spreads the chain entries over
  // far more buckets, so the walk visits fewer false candidates in text
  // regions (measured -4 s a set on the practice set for +80 bytes, the
  // length-3 matches a three-byte hash would also find). The multiply is
  // Math.imul so the low 32 bits stay exact for a four-byte value.
  const v = ((data[p] << 24) | (data[p + 1] << 16) | (data[p + 2] << 8) | data[p + 3]) >>> 0;
  return ((Math.imul(v, 2654435761)) >>> 17) & HMASK;
}

// Longest match of data[pos..] against data[pos-dist..], capped at maxLen.
function matchLen(data, words, pos, dist, maxLen) {
  const start = pos - dist;
  let len = 0;
  const limit = Math.min(maxLen, data.length - pos);
  if (words !== null) {
    while (
      len + 4 <= limit &&
      ((pos + len) & 3) === 0 &&
      ((start + len) & 3) === 0 &&
      words[(pos + len) >>> 2] === words[(start + len) >>> 2]
    ) {
      len += 4;
    }
  }
  while (len < limit && data[start + len] === data[pos + len]) len++;
  return len;
}

// Walk the hash chain at pos, writing [dist, len] pairs into the reusable
// scratch arrays, and return how many were found. Nothing is allocated:
// the caller passes its own buffers, so the inner loop of the search stays
// free of garbage collection pauses.
function scanChain(data, words, pos, head, prev, limit, outD, outL) {
  if (pos + 3 >= data.length) return 0;
  let cand = head[hashAt(data, pos)];
  let count = 0;
  let found = 0;
  // Only record-length matches are kept: the chain is walked most recent
  // first, so distances grow as the walk goes on, and a match that is no
  // longer than an earlier (nearer) one can never win the parse — its
  // length costs at least as much and its distance costs more. Keeping
  // only the Pareto-optimal few makes the shared table small and the
  // dynamic program fast. The walk also stops once a match of 32 or more
  // is found: in flat regions that happens on the first candidate, so the
  // long chains of repeated rows cost almost nothing to search.
  let bestLen = 0;
  while (cand !== -1 && count < limit) {
    const dist = pos - cand;
    if (dist > 32768) break;
    const len = matchLen(data, words, pos, dist, 258);
    if (len >= 3 && len > bestLen) {
      bestLen = len;
      outD[found] = dist;
      outL[found] = len;
      found++;
      if (len >= 32) break;
    }
    cand = prev[cand];
    count++;
  }
  return found;
}

// Find every LZ77 match candidate of one block in a single chain walk.
// The chains depend only on the data and on the insertion order (every
// position, in increasing order), never on how a parse uses them — so the
// greedy pass and every optimal-parse round all read the same candidates
// from this one table instead of each walking the chains again. Returned
// as flat arrays: candidates for position p live in dists/lens between
// starts[p] and starts[p+1].
function findMatches(data) {
  const words = data.byteOffset % 4 === 0 ? new Uint32Array(data.buffer, data.byteOffset, data.length >>> 2) : null;
  const head = new Int32Array(HSIZE).fill(-1);
  const prev = new Int32Array(data.length).fill(-1);
  const counts = new Int32Array(data.length + 1);
  const outD = new Int32Array(40);
  const outL = new Int32Array(40);
  const dists = [];
  const lens = [];
  for (let pos = 0; pos < data.length; pos++) {
    const m = scanChain(data, words, pos, head, prev, MATCH_CHAIN, outD, outL);
    counts[pos] = m;
    for (let i = 0; i < m; i++) {
      dists.push(outD[i]);
      lens.push(outL[i]);
    }
    if (pos + 3 < data.length) {
      const h = hashAt(data, pos);
      prev[pos] = head[h];
      head[h] = pos;
    }
  }
  const starts = new Int32Array(data.length + 1);
  for (let p = 0; p < data.length; p++) starts[p + 1] = starts[p] + counts[p];
  return { starts, dists: Int32Array.from(dists), lens: Int32Array.from(lens) };
}

// Greedy lazy pass over one block, returning literal/length and distance
// frequencies for the cost model. Reads its matches from the shared table.
function greedyStats(data, matches) {
  const { starts, dists, lens } = matches;
  const litF = new Float64Array(286);
  const distF = new Float64Array(30);
  let pos = 0;
  while (pos < data.length) {
    let bestLen = 0;
    let bestDist = 0;
    for (let i = starts[pos]; i < starts[pos + 1]; i++) {
      if (lens[i] > bestLen) {
        bestLen = lens[i];
        bestDist = dists[i];
      }
    }
    if (bestLen >= 3) {
      let lazyLen = 0;
      if (pos + 1 < data.length) {
        for (let i = starts[pos + 1]; i < starts[pos + 2]; i++) {
          if (lens[i] > lazyLen) lazyLen = lens[i];
        }
      }
      if (lazyLen > bestLen) {
        litF[data[pos]]++;
        pos++;
        continue;
      }
      litF[LSYM[bestLen]]++;
      distF[DSYM[bestDist]]++;
      pos += bestLen;
    } else {
      litF[data[pos]]++;
      pos++;
    }
  }
  litF[256]++;
  return { litF, distF };
}

// Bit costs from frequencies, with unseen symbols given a flat cost so the
// parser can still use them. Returns per-literal costs, per-length match
// costs and per-distance costs.
function costsFrom(litF, distF) {
  let litTotal = 0;
  let distTotal = 0;
  for (let i = 0; i < 286; i++) litTotal += litF[i];
  for (let i = 0; i < 30; i++) distTotal += distF[i];
  const litC = new Float64Array(286);
  for (let i = 0; i < 286; i++) {
    litC[i] = litF[i] > 0 ? Math.max(0.5, -Math.log2(litF[i] / litTotal)) : 11;
  }
  const distC = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) {
    const f = distF[DSYM[d]];
    distC[d] = f > 0 ? Math.max(0.5, -Math.log2(f / distTotal)) + DEXT[d] : 10 + DEXT[d];
  }
  const lenC = new Float64Array(259);
  for (let l = 3; l <= 258; l++) lenC[l] = litC[LSYM[l]] + LEXT[l];
  return { litC, distC, lenC };
}

// Optimal parse of one block by dynamic programming, reading its match
// candidates from the shared table. Returns the token stream: `syms` holds
// literals (0..255) and length symbols (257..285), `dists` the distance of
// each match (0 for literals), `lens` the match length (0 for literals).
function parseOptimal(data, costs, matches) {
  const n = data.length;
  const { starts, dists, lens } = matches;
  const { litC, distC, lenC } = costs;
  const cost = new Float64Array(n + 1).fill(Infinity);
  const from = new Int32Array(n + 1);
  const plen = new Uint16Array(n + 1);
  const pdist = new Int32Array(n + 1);
  cost[0] = 0;
  for (let pos = 0; pos < n; pos++) {
    const base = cost[pos];
    if (base !== Infinity) {
      const lit = base + litC[data[pos]];
      if (lit < cost[pos + 1]) {
        cost[pos + 1] = lit;
        from[pos + 1] = pos;
        plen[pos + 1] = 0;
        pdist[pos + 1] = 0;
      }
      if (pos + 2 < n) {
        let longest = 0;
        let longestD = 0;
        for (let i = starts[pos]; i < starts[pos + 1]; i++) {
          const d = dists[i];
          const l = lens[i];
          if (l > longest) {
            longest = l;
            longestD = d;
          }
          const c = base + lenC[l] + distC[d];
          if (c < cost[pos + l]) {
            cost[pos + l] = c;
            from[pos + l] = pos;
            plen[pos + l] = l;
            pdist[pos + l] = d;
          }
        }
        if (longest >= 3) {
          for (const l of LSTEPS) {
            if (l > longest) break;
            if (l === longest) continue;
            const c = base + lenC[l] + distC[longestD];
            if (c < cost[pos + l]) {
              cost[pos + l] = c;
              from[pos + l] = pos;
              plen[pos + l] = l;
              pdist[pos + l] = longestD;
            }
          }
        }
      }
    }
  }
  const syms = [];
  const tokDists = [];
  const tokLens = [];
  let p = n;
  while (p > 0) {
    const f = from[p];
    const l = plen[p];
    if (l === 0) {
      syms.push(data[f]);
      tokDists.push(0);
      tokLens.push(0);
    } else {
      syms.push(LSYM[l]);
      tokDists.push(pdist[p]);
      tokLens.push(l);
    }
    p = f;
  }
  syms.reverse();
  tokDists.reverse();
  tokLens.reverse();
  return { syms, dists: tokDists, lens: tokLens };
}

// Frequencies of a token stream, for the next parse round's cost model.
function tokenStats(tokens) {
  const litF = new Float64Array(286);
  const distF = new Float64Array(30);
  for (let i = 0; i < tokens.syms.length; i++) {
    litF[tokens.syms[i]]++;
    if (tokens.dists[i] !== 0) distF[DSYM[tokens.dists[i]]]++;
  }
  litF[256]++;
  return { litF, distF };
}

// Estimated bit cost of a token stream under a cost model, for comparing
// two parses without encoding either.
function tokenBits(tokens, costs) {
  let bits = 0;
  for (let i = 0; i < tokens.syms.length; i++) {
    const s = tokens.syms[i];
    if (s < 257) bits += costs.litC[s];
    else bits += costs.lenC[tokens.lens[i]] + costs.distC[tokens.dists[i]];
  }
  return bits + costs.litC[256];
}

// ---------------------------------------------------------------------------
// Huffman code lengths from frequencies, limited to `maxBits`, by the
// package-merge algorithm: L-1 rounds of packaging the previous list and
// merging it with the singleton symbols; a symbol's length is how many of
// the first 2n-2 packages of the final list contain it. Unlike a plain
// Huffman tree build this never produces a code longer than the limit, so a
// dynamic block is always available. Ties break by smallest symbol, so
// equal frequencies always give the same code.
// ---------------------------------------------------------------------------
function huffmanLens(freq, maxBits) {
  const n = freq.length;
  const lens = new Uint8Array(n);
  const present = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) present.push(i);
  if (present.length === 0) return lens;
  if (present.length === 1) {
    lens[present[0]] = 1;
    return lens;
  }
  const lighter = (a, b) => a.w - b.w || a.min - b.min;
  const singles = present.map((s) => ({ w: freq[s], min: s, syms: [s] }));
  singles.sort(lighter);
  let level = singles;
  for (let round = 1; round < maxBits; round++) {
    const packed = [];
    for (let i = 0; i + 1 < level.length; i += 2) {
      const a = level[i];
      const b = level[i + 1];
      packed.push({ w: a.w + b.w, min: a.min < b.min ? a.min : b.min, syms: a.syms.concat(b.syms) });
    }
    const merged = [];
    let a = 0;
    let b = 0;
    while (a < packed.length && b < singles.length) {
      if (lighter(packed[a], singles[b]) <= 0) merged.push(packed[a++]);
      else merged.push(singles[b++]);
    }
    while (a < packed.length) merged.push(packed[a++]);
    while (b < singles.length) merged.push(singles[b++]);
    level = merged;
  }
  const take = Math.min(level.length, 2 * present.length - 2);
  for (let i = 0; i < take; i++) {
    for (const s of level[i].syms) lens[s]++;
  }
  for (const s of present) if (lens[s] === 0) lens[s] = maxBits;
  return lens;
}

// Canonical Huffman codes from code lengths.
function canonical(lens) {
  const maxBits = Math.max(0, ...lens);
  const count = new Uint16Array(maxBits + 1);
  for (const l of lens) if (l > 0) count[l]++;
  const next = new Uint16Array(maxBits + 1);
  let code = 0;
  for (let b = 1; b <= maxBits; b++) {
    code = (code + count[b - 1]) << 1;
    next[b] = code;
  }
  const codes = new Uint16Array(lens.length);
  for (let i = 0; i < lens.length; i++) {
    if (lens[i] > 0) codes[i] = next[lens[i]]++;
  }
  return { codes, lens };
}

function reverseBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) {
    r = (r << 1) | (code & 1);
    code >>>= 1;
  }
  return r;
}

class BitSink {
  constructor() {
    this.bytes = new Uint8Array(1 << 16);
    this.at = 0;
    this.buf = 0;
    this.cnt = 0;
  }
  grow(extra) {
    if (this.at + extra + 8 > this.bytes.length) {
      const bigger = new Uint8Array(this.bytes.length * 2);
      bigger.set(this.bytes.subarray(0, this.at));
      this.bytes = bigger;
    }
  }
  bits(value, len) {
    this.buf |= (value & ((1 << len) - 1)) << this.cnt;
    this.cnt += len;
    while (this.cnt >= 8) {
      this.grow(1);
      this.bytes[this.at++] = this.buf & 0xff;
      this.buf >>>= 8;
      this.cnt -= 8;
    }
  }
  code(code, len) {
    this.bits(reverseBits(code, len), len);
  }
  align() {
    if (this.cnt > 0) {
      this.grow(1);
      this.bytes[this.at++] = this.buf & 0xff;
      this.buf = 0;
      this.cnt = 0;
    }
  }
  // Snapshot without the final byte padding: full bytes plus the pending
  // partial byte. Non-final deflate blocks must be concatenated at the bit
  // level, so blocks are merged from snapshots, never from finish().
  snap() {
    return { bytes: this.bytes.subarray(0, this.at), buf: this.buf, cnt: this.cnt };
  }
  // Replay another writer's snapshot into this one, skipping its first
  // `skip` bits (the seed bits it was built with).
  replay(snap, skip) {
    const { bytes, buf, cnt } = snap;
    if (bytes.length === 0) {
      if (cnt > skip) this.bits(buf >> skip, cnt - skip);
      return;
    }
    if (skip === 0) {
      for (let i = 0; i < bytes.length; i++) this.bits(bytes[i], 8);
    } else {
      this.bits(bytes[0] >> skip, 8 - skip);
      for (let i = 1; i < bytes.length; i++) this.bits(bytes[i], 8);
    }
    if (cnt > 0) this.bits(buf, cnt);
  }
  raw(data) {
    this.grow(data.length);
    this.bytes.set(data, this.at);
    this.at += data.length;
  }
  finish() {
    this.align();
    return this.bytes.subarray(0, this.at);
  }
}

// Fixed Huffman codes (RFC 1951 section 3.2.6).
const FIXED_LIT = (() => {
  const lens = new Uint8Array(288);
  for (let i = 0; i < 144; i++) lens[i] = 8;
  for (let i = 144; i < 256; i++) lens[i] = 9;
  for (let i = 256; i < 280; i++) lens[i] = 7;
  for (let i = 280; i < 288; i++) lens[i] = 8;
  return canonical(lens);
})();
const FIXED_DIST = (() => canonical(new Uint8Array(30).fill(5)))();

// Order the code-length code's lengths are written in (RFC 1951 3.2.7).
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

// Run-length encode a sequence of code lengths with symbols 16/17/18.
function rleLens(lens) {
  const out = [];
  let i = 0;
  while (i < lens.length) {
    const v = lens[i];
    let run = 1;
    while (i + run < lens.length && lens[i + run] === v) run++;
    if (v === 0) {
      let left = run;
      while (left >= 11) {
        const take = Math.min(left, 138);
        out.push([18, take - 11]);
        left -= take;
      }
      if (left >= 3) {
        out.push([17, left - 3]);
        left = 0;
      }
      while (left > 0) {
        out.push([0, 0]);
        left--;
      }
    } else {
      out.push([v, 0]);
      let left = run - 1;
      while (left >= 3) {
        const take = Math.min(left, 6);
        out.push([16, take - 3]);
        left -= take;
      }
      while (left > 0) {
        out.push([v, 0]);
        left--;
      }
    }
    i += run;
  }
  return out;
}

// Write a token stream with the given literal and distance codes.
function writeTokens(w, tokens, litCodes, litLens, distCodes, distLens) {
  const { syms, dists, lens } = tokens;
  for (let i = 0; i < syms.length; i++) {
    const s = syms[i];
    w.code(litCodes.codes[s], litLens[s]);
    if (s >= 257) {
      const extra = LE[s - 257];
      if (extra > 0) w.bits(lens[i] - LB[s - 257], extra);
      const d = dists[i];
      const ds = DSYM[d];
      w.code(distCodes.codes[ds], distLens[ds]);
      const dextra = DE[ds];
      if (dextra > 0) w.bits(d - DB[ds], dextra);
    }
  }
  w.code(litCodes.codes[256], litLens[256]);
}

// One token stream as a dynamic-Huffman block. Always valid: package-merge
// never exceeds the length limit.
function writeDynamic(w, tokens, isLast) {
  const { syms, dists } = tokens;
  const litF = new Float64Array(286);
  const distF = new Float64Array(30);
  for (let i = 0; i < syms.length; i++) {
    litF[syms[i]]++;
    if (dists[i] !== 0) distF[DSYM[dists[i]]]++;
  }
  litF[256]++;
  if (dists.every((d) => d === 0)) distF[0] = 1;
  const litLens = huffmanLens(litF, 15);
  const distLens = huffmanLens(distF, 15);
  let hlit = 286;
  while (hlit > 257 && litLens[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLens[hdist - 1] === 0) hdist--;
  const all = [...litLens.subarray(0, hlit), ...distLens.subarray(0, hdist)];
  const rle = rleLens(all);
  const clF = new Float64Array(19);
  for (const [s] of rle) clF[s]++;
  const clLens = huffmanLens(clF, 7);
  let hclen = 19;
  while (hclen > 4 && clLens[CL_ORDER[hclen - 1]] === 0) hclen--;
  const litCodes = canonical(litLens);
  const distCodes = canonical(distLens);
  const clCodes = canonical(clLens);
  w.bits(isLast ? 1 : 0, 1);
  w.bits(2, 2);
  w.bits(hlit - 257, 5);
  w.bits(hdist - 1, 5);
  w.bits(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) w.bits(clLens[CL_ORDER[i]], 3);
  for (const [s, extra] of rle) {
    w.code(clCodes.codes[s], clLens[s]);
    if (s === 16) w.bits(extra, 2);
    else if (s === 17) w.bits(extra, 3);
    else if (s === 18) w.bits(extra, 7);
  }
  writeTokens(w, tokens, litCodes, litLens, distCodes, distLens);
}

// One token stream as a fixed-Huffman block (always valid).
function writeFixed(w, tokens, isLast) {
  w.bits(isLast ? 1 : 0, 1);
  w.bits(1, 2);
  writeTokens(w, tokens, FIXED_LIT, FIXED_LIT.lens, FIXED_DIST, FIXED_DIST.lens);
}

// Bit cost of writing tokens[a..b) with their own Huffman trees, estimated
// from the tokens' own frequencies: the entropy of the literal/length and
// distance symbols, the extra bits of the lengths and distances, and a
// fixed allowance for the block header. Used only to decide where to split;
// the final choice between split and unsplit is by exact written bits.
function segmentEntropy(tokens, a, b) {
  const litF = new Float64Array(286);
  const distF = new Float64Array(30);
  let extra = 0;
  for (let i = a; i < b; i++) {
    const s = tokens.syms[i];
    litF[s]++;
    if (s >= 257) {
      extra += LE[s - 257];
      const ds = DSYM[tokens.dists[i]];
      distF[ds]++;
      extra += DE[ds];
    }
  }
  litF[256]++;
  let bits = extra + 300;
  let lt = 0;
  let dt = 0;
  for (let i = 0; i < 286; i++) lt += litF[i];
  for (let i = 0; i < 30; i++) dt += distF[i];
  for (let i = 0; i < 286; i++) if (litF[i] > 0) bits += litF[i] * -Math.log2(litF[i] / lt);
  for (let i = 0; i < 30; i++) if (distF[i] > 0) bits += distF[i] * -Math.log2(distF[i] / dt);
  return bits;
}

// Split points of a token stream, top-down: a segment is split at the best
// of its quarter points when the two halves, each with its own Huffman
// trees, cost fewer estimated bits than the whole. Returns the list of
// [start, end) token ranges; a single range when no split helps. Screenshots
// mix flat panels, text and photo patches, so their token statistics change
// along the stream and a split usually pays for its header.
function splitTokens(tokens) {
  const n = tokens.syms.length;
  const ranges = [];
  const walk = (a, b, depth) => {
    const whole = segmentEntropy(tokens, a, b);
    if (depth === 0 || b - a < 512) {
      ranges.push([a, b]);
      return;
    }
    let best = Infinity;
    let bestM = -1;
    for (const f of [0.25, 0.5, 0.75]) {
      const m = a + Math.floor((b - a) * f);
      if (m <= a || m >= b) continue;
      const v = segmentEntropy(tokens, a, m) + segmentEntropy(tokens, m, b);
      if (v < best) {
        best = v;
        bestM = m;
      }
    }
    if (bestM === -1 || best >= whole) {
      ranges.push([a, b]);
      return;
    }
    walk(a, bestM, depth - 1);
    walk(bestM, b, depth - 1);
  };
  walk(0, n, 3);
  return ranges;
}

// Encode one block as dynamic, fixed and stored; keep the smallest. A
// fourth candidate splits the token stream where its statistics change,
// giving each segment its own Huffman trees. `offset` is the bit position
// this block starts at inside the stream (0..7): each candidate writer is
// seeded with that many zero bits first, so a stored block's byte alignment
// lands on the stream's byte boundary, not the candidate's own. Returns the
// winning snapshot, its bit length (seed bits excluded) and the offset the
// next block starts at.
function encodeBlock(data, isLast, offset) {
  // One chain walk finds every match candidate; the greedy pass and every
  // optimal-parse round all read from that table.
  const matches = findMatches(data);
  const stats = greedyStats(data, matches);
  let tokens = parseOptimal(data, costsFrom(stats.litF, stats.distF), matches);
  let bestTokens = tokens;
  for (let round = 1; round < PARSE_ROUNDS; round++) {
    // Re-estimate the bit costs from the tokens the last parse actually
    // used, then re-parse under that model; keep whichever parse costs
    // fewer bits under the new model.
    const model = costsFrom(...Object.values(tokenStats(tokens)));
    const again = parseOptimal(data, model, matches);
    if (tokenBits(again, model) < tokenBits(tokens, model)) bestTokens = again;
    tokens = again;
  }
  const seed = (w) => {
    if (offset > 0) w.bits(0, offset);
    return w;
  };
  const candidates = [];
  const dyn = seed(new BitSink());
  writeDynamic(dyn, bestTokens, isLast);
  candidates.push(dyn);
  const fix = seed(new BitSink());
  writeFixed(fix, bestTokens, isLast);
  candidates.push(fix);
  // Stored: one deflate stored block per 65535 bytes, BFINAL on the last
  // piece only when this is the stream's last block.
  const stored = seed(new BitSink());
  let at = 0;
  while (true) {
    const chunk = data.subarray(at, Math.min(data.length, at + 65535));
    const lastPiece = at + chunk.length >= data.length;
    stored.bits(isLast && lastPiece ? 1 : 0, 1);
    stored.bits(0, 2);
    stored.align();
    stored.grow(4 + chunk.length);
    stored.bytes[stored.at++] = chunk.length & 0xff;
    stored.bytes[stored.at++] = (chunk.length >>> 8) & 0xff;
    stored.bytes[stored.at++] = ~chunk.length & 0xff;
    stored.bytes[stored.at++] = (~chunk.length >>> 8) & 0xff;
    stored.raw(chunk);
    at += chunk.length;
    if (lastPiece) break;
  }
  candidates.push(stored);
  // Split: the token stream cut where its statistics change, each segment
  // written with its own dynamic or fixed Huffman trees. Only the last
  // segment of the stream's last block carries BFINAL.
  const split = seed(new BitSink());
  let off = offset;
  for (const [a, b] of splitTokens(bestTokens)) {
    const sub = {
      syms: bestTokens.syms.slice(a, b),
      dists: bestTokens.dists.slice(a, b),
      lens: bestTokens.lens.slice(a, b),
    };
    const lastSeg = isLast && b === bestTokens.syms.length;
    const segDyn = new BitSink();
    if (off > 0) segDyn.bits(0, off);
    writeDynamic(segDyn, sub, lastSeg);
    const segFix = new BitSink();
    if (off > 0) segFix.bits(0, off);
    writeFixed(segFix, sub, lastSeg);
    const dynBits = segDyn.at * 8 + segDyn.cnt - off;
    const fixBits = segFix.at * 8 + segFix.cnt - off;
    const win = dynBits <= fixBits ? segDyn : segFix;
    split.replay(win.snap(), off);
    off = (off + Math.min(dynBits, fixBits)) % 8;
  }
  candidates.push(split);
  let best = null;
  let bestLen = Infinity;
  for (const c of candidates) {
    const bits = c.at * 8 + c.cnt - offset;
    if (bits < bestLen) {
      bestLen = bits;
      best = c;
    }
  }
  return { snap: best.snap(), bits: bestLen, nextOffset: (offset + bestLen) % 8 };
}

// A whole zlib stream of `data` by iterated optimal parsing, or Node zlib
// level 9 when that is smaller. Level 9 is always run and the smaller kept:
// the optimal parse usually wins, but on palette data level 9 has beaten it
// by over a kilobyte, so skipping the comparison to save time costs real
// bytes. Blocks are concatenated at the bit level through one shared writer.
function deflateBest(data) {
  const out = new BitSink();
  let offset = 0;
  for (let at = 0; at < data.length; at += BLOCK_BYTES) {
    const block = data.subarray(at, Math.min(data.length, at + BLOCK_BYTES));
    const enc = encodeBlock(block, at + BLOCK_BYTES >= data.length, offset);
    out.replay(enc.snap, offset);
    offset = enc.nextOffset;
  }
  const body = out.finish();
  const mine = new Uint8Array(2 + body.length + 4);
  mine[0] = 0x78;
  mine[1] = 0x9c;
  mine.set(body, 2);
  new DataView(mine.buffer).setUint32(2 + body.length, adlerOf(data));
  const plain = deflateSync(data, { level: 9, memLevel: 9 });
  return plain.length < mine.length ? new Uint8Array(plain.buffer, plain.byteOffset, plain.length) : mine;
}

// ---------------------------------------------------------------------------
// Whole-image encode: pick the best colour form and filter, deflate it best,
// assemble the PNG, and verify it decodes back to the same pixels.
// ---------------------------------------------------------------------------
function chunkOverhead(form) {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}

function encodeImage(rgba) {
  const forms = candidateForms(rgba);
  // Screen every form with every filter candidate at zlib level 6: the
  // five fixed filters, and the four adaptive variants from the two-pass
  // filter (byte-cost, minimum-sum, fewest-pairs, brute-force). Level 6
  // ranks the candidates the same way level 9 does, at a fraction of
  // the cost.
  let best = null;
  for (const form of forms) {
    const overhead = chunkOverhead(form);
    const consider = (raw) => {
      const zlib = deflateSync(raw, { level: 6, memLevel: 8 });
      const bytes = zlib.length + overhead;
      if (best === null || bytes < best.bytes) best = { form, raw, bytes };
    };
    for (let t = 0; t < 5; t++) consider(filterFixed(form.samples, W, H, form.bpp, t));
    const adaptive = filterTwoPass(form.samples, W, H, form.bpp, form.ct !== 3);
    consider(adaptive.byCost);
    consider(adaptive.bySum);
    consider(adaptive.byPairs);
    if (adaptive.byBrute !== null) consider(adaptive.byBrute);
  }
  const idat = deflateBest(best.raw);
  const form = best.form;
  const chunks = [['IHDR', headerChunk(W, H, form.ct)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  const png = assemble(chunks);
  // Verify: the written PNG must decode back to exactly these pixels.
  const back = readPng(png);
  if (back.w !== W || back.h !== H) throw new Error('verification: wrong size');
  const a = back.rgba;
  for (let i = 0; i < rgba.length; i++) {
    if (a[i] !== rgba[i]) throw new Error(`verification: pixel byte ${i} differs`);
  }
  return png;
}

// ---------------------------------------------------------------------------
// Main: every instance directory under the input dir, in sorted order.
// ---------------------------------------------------------------------------
for (const id of readdirSync(INPUT_DIR).sort()) {
  const image = readPng(new Uint8Array(readFileSync(join(INPUT_DIR, id, 'image.png'))));
  if (image.w !== W || image.h !== H) throw new Error(`${id}: wrong size`);
  const png = encodeImage(image.rgba);
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'image.png'), png);
}
