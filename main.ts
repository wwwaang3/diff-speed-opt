import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { setFlagsFromString } from 'node:v8';

setFlagsFromString('--no-incremental-marking');

const { run, myersDiffIds } = (await import(new URL('./solve.js', import.meta.url).href)) as {
  run: (input: unknown) => string;
  myersDiffIds: (a: Int32Array, aOff: number, n: number, b: Int32Array, bOff: number, m: number, prefix: number, maxId?: number) => {
    changes: number[];
    deleted: number;
    inserted: number;
  };
};

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const CONTEXT = 3;

const rawBuf = readFileSync(join(INPUT_DIR, 'cases.json'));

// Byte-level JSON scanner for array of { id, input: { old, new } } -> avoids decoding 8.5 MB UTF-8!
function skipWs(buf: Buffer, p: number): number {
  const n = buf.length;
  while (p < n) {
    const c = buf[p];
    if (c === 32 || c === 9 || c === 10 || c === 13) p++;
    else break;
  }
  return p;
}

function scanString(buf: Buffer, p: number): { start: number; end: number; next: number; simple: boolean } {
  // buf[p] === 34 ('"')
  const start = p + 1;
  let i = start;
  let simple = true;
  const n = buf.length;
  while (i < n) {
    const c = buf[i];
    if (c === 34) return { start, end: i, next: i + 1, simple };
    if (c === 92) { // '\\'
      const nx = buf[i + 1];
      if (nx !== 110 && nx !== 114) simple = false; // only \n and \r are simple
      i += 2;
      continue;
    }
    i++;
  }
  throw new Error('Unterminated JSON string');
}

function skipValue(buf: Buffer, p: number): number {
  p = skipWs(buf, p);
  const c = buf[p];
  if (c === 34) return scanString(buf, p).next;
  if (c === 123 || c === 91) {
    let depth = 1;
    p++;
    while (p < buf.length && depth > 0) {
      const ch = buf[p];
      if (ch === 34) { p = scanString(buf, p).next; continue; }
      if (ch === 123 || ch === 91) depth++;
      else if (ch === 125 || ch === 93) depth--;
      p++;
    }
    return p;
  }
  while (p < buf.length) {
    const ch = buf[p];
    if (ch === 44 || ch === 125 || ch === 93 || ch === 32 || ch === 10 || ch === 13 || ch === 9) break;
    p++;
  }
  return p;
}

interface RawCase {
  oldStart: number; oldEnd: number; oldSimple: boolean;
  newStart: number; newEnd: number; newSimple: boolean;
}

function parseCasesRaw(buf: Buffer): RawCase[] | null {
  const cases: RawCase[] = [];
  let p = skipWs(buf, 0);
  if (buf[p] !== 91) return null; // '['
  p = skipWs(buf, p + 1);
  while (p < buf.length && buf[p] !== 93) {
    if (buf[p] !== 123) return null; // '{'
    p = skipWs(buf, p + 1);
    let oldS = -1, oldE = -1, oldSim = true;
    let newS = -1, newE = -1, newSim = true;
    while (p < buf.length && buf[p] !== 125) {
      if (buf[p] !== 34) return null;
      const k = scanString(buf, p);
      const keyLen = k.end - k.start;
      p = skipWs(buf, k.next);
      if (buf[p] !== 58) return null; // ':'
      p = skipWs(buf, p + 1);
      if (keyLen === 5 && buf[k.start] === 105 && buf[k.start + 1] === 110 && buf[k.start + 2] === 112 && buf[k.start + 3] === 117 && buf[k.start + 4] === 116) {
        // "input": { ... }
        if (buf[p] !== 123) return null;
        p = skipWs(buf, p + 1);
        while (p < buf.length && buf[p] !== 125) {
          if (buf[p] !== 34) return null;
          const ik = scanString(buf, p);
          const ikLen = ik.end - ik.start;
          p = skipWs(buf, ik.next);
          if (buf[p] !== 58) return null;
          p = skipWs(buf, p + 1);
          if (ikLen === 3 && buf[ik.start] === 111 && buf[ik.start + 1] === 108 && buf[ik.start + 2] === 100 && buf[p] === 34) {
            const v = scanString(buf, p);
            oldS = v.start; oldE = v.end; oldSim = v.simple; p = v.next;
          } else if (ikLen === 3 && buf[ik.start] === 110 && buf[ik.start + 1] === 101 && buf[ik.start + 2] === 119 && buf[p] === 34) {
            const v = scanString(buf, p);
            newS = v.start; newE = v.end; newSim = v.simple; p = v.next;
          } else {
            p = skipValue(buf, p);
          }
          p = skipWs(buf, p);
          if (buf[p] === 44) p = skipWs(buf, p + 1);
        }
        p++; // '}'
      } else {
        p = skipValue(buf, p);
      }
      p = skipWs(buf, p);
      if (buf[p] === 44) p = skipWs(buf, p + 1);
    }
    p++; // '}'
    if (oldS < 0 || newS < 0) return null;
    cases.push({ oldStart: oldS, oldEnd: oldE, oldSimple: oldSim, newStart: newS, newEnd: newE, newSimple: newSim });
    p = skipWs(buf, p);
    if (buf[p] === 44) p = skipWs(buf, p + 1);
  }
  return cases;
}

// Reusable raw line index buffers (sized tightly to avoid cold Linux page faults!)
let lineStartsA = new Int32Array(40960);
let lineEndsA = new Int32Array(40960);
let lineStartsB = new Int32Array(40960);
let lineEndsB = new Int32Array(40960);
let aIdsBuf = new Int32Array(40960);
let bIdsBuf = new Int32Array(40960);

// Single-pass tight JS scan (zero C++ indexOf boundary overhead!)
function splitRawLines(buf: Buffer, start: number, end: number, isA: boolean): number {
  let starts = isA ? lineStartsA : lineStartsB;
  let ends = isA ? lineEndsA : lineEndsB;
  let cap = starts.length;
  let count = 0;
  let pos = start;
  let i = start;
  while (i < end) {
    if (buf[i] === 92) { // '\\'
      if (buf[i + 1] === 110) { // 'n'
        i += 2;
        if (count === cap) {
          cap *= 2;
          const ns = new Int32Array(cap); ns.set(starts);
          const ne = new Int32Array(cap); ne.set(ends);
          starts = ns; ends = ne;
          if (isA) { lineStartsA = ns; lineEndsA = ne; }
          else { lineStartsB = ns; lineEndsB = ne; }
        }
        starts[count] = pos;
        ends[count] = i;
        count++;
        pos = i;
        continue;
      }
      i += 2;
      continue;
    }
    i++;
  }
  if (pos < end) {
    if (count === cap) {
      cap *= 2;
      const ns = new Int32Array(cap); ns.set(starts);
      const ne = new Int32Array(cap); ne.set(ends);
      starts = ns; ends = ne;
      if (isA) { lineStartsA = ns; lineEndsA = ne; }
      else { lineStartsB = ns; lineEndsB = ne; }
    }
    starts[count] = pos;
    ends[count] = end;
    count++;
  }
  return count;
}

function bytesEqual(buf: Buffer, s1: number, e1: number, s2: number, e2: number): boolean {
  const len = e1 - s1;
  if (len !== e2 - s2) return false;
  if (len === 0) return true;
  if (buf[s1] !== buf[s2] || buf[e1 - 1] !== buf[e2 - 1]) return false;
  for (let i = 1; i < len - 1; i++) {
    if (buf[s1 + i] !== buf[s2 + i]) return false;
  }
  return true;
}

// Ultra-fast O(1) 4-sample 32-bit line hash (verified byte-exact on HT hit!)
function hashLine(buf: Buffer, s: number, e: number): number {
  const len = e - s;
  let h = Math.imul(len ^ 0x9e3779b1, 0x85ebca6b);
  if (len >= 4) {
    const w0 = (buf[s] | (buf[s + 1] << 8) | (buf[s + 2] << 16) | (buf[s + 3] << 24));
    const m = s + (len >>> 1) - 2;
    const w1 = (buf[m] | (buf[m + 1] << 8) | (buf[m + 2] << 16) | (buf[m + 3] << 24));
    const l = e - 4;
    const w2 = (buf[l] | (buf[l + 1] << 8) | (buf[l + 2] << 16) | (buf[l + 3] << 24));
    h = Math.imul(h ^ w0, 0xc2b2ae35);
    h = Math.imul(h ^ w1, 0x27d4eb2f);
    h = Math.imul(h ^ w2, 0x165667b1);
  } else {
    for (let i = s; i < e; i++) h = Math.imul(h ^ buf[i], 16777619);
  }
  h ^= h >>> 16;
  return h >>> 0;
}

// Reusable open-addressing hash table (cleared via stamp per case -> zero cross-case caching!)
let htCap = 65536;
let htStamp = new Uint32Array(htCap);
let htHash = new Uint32Array(htCap);
let htStart = new Int32Array(htCap);
let htEnd = new Int32Array(htCap);
let htId = new Int32Array(htCap);
let curStamp = 0;

function ensureHT(minCap: number): void {
  if (htCap >= minCap) return;
  while (htCap < minCap) htCap *= 2;
  htStamp = new Uint32Array(htCap);
  htHash = new Uint32Array(htCap);
  htStart = new Int32Array(htCap);
  htEnd = new Int32Array(htCap);
  htId = new Int32Array(htCap);
  curStamp = 0;
}

// Growable output byte writer (2.2 MB covers 4 practice answers with zero cold extra pages!)
let outBuf = Buffer.allocUnsafe(2_400_000);
let outPos = 0;

function ensureOut(extra: number): void {
  if (outPos + extra > outBuf.length) {
    const next = Buffer.allocUnsafe(Math.max(outBuf.length * 2, outPos + extra + 65536));
    outBuf.copy(next, 0, 0, outPos);
    outBuf = next;
  }
}

function writeAscii(s: string): void {
  const len = s.length;
  ensureOut(len);
  for (let i = 0; i < len; i++) outBuf[outPos++] = s.charCodeAt(i);
}

function writeRawLine(buf: Buffer, opByte: number, s: number, e: number): void {
  const len = e - s;
  const hasNl = len >= 2 && buf[e - 2] === 92 && buf[e - 1] === 110;
  ensureOut(len + 8);
  outBuf[outPos++] = opByte;
  buf.copy(outBuf, outPos, s, e);
  outPos += len;
  if (!hasNl) {
    // \n%\n in JSON -> 0x5c 0x6e 0x25 0x5c 0x6e
    outBuf[outPos++] = 92;
    outBuf[outPos++] = 110;
    outBuf[outPos++] = 37;
    outBuf[outPos++] = 92;
    outBuf[outPos++] = 110;
  }
}

const rawCases = parseCasesRaw(rawBuf);
if (!rawCases) {
  const cases = JSON.parse(rawBuf.toString('utf8')) as { id: string; input: unknown }[];
  const answers: string[] = [];
  for (const c of cases) answers.push(run(c.input));
  writeFileSync(join(OUTPUT_DIR, 'answers.json'), JSON.stringify(answers));
} else {
  ensureOut(16);
  outBuf[outPos++] = 91; // '['
  for (let ci = 0; ci < rawCases.length; ci++) {
    if (ci > 0) { ensureOut(2); outBuf[outPos++] = 44; } // ','
    const rc = rawCases[ci];
    if (!rc.oldSimple || !rc.newSimple) {
      const oldStr = JSON.parse(rawBuf.subarray(rc.oldStart - 1, rc.oldEnd + 1).toString('utf8'));
      const newStr = JSON.parse(rawBuf.subarray(rc.newStart - 1, rc.newEnd + 1).toString('utf8'));
      const ans = JSON.stringify(run({ old: oldStr, new: newStr }));
      const b = Buffer.from(ans, 'utf8');
      ensureOut(b.length);
      b.copy(outBuf, outPos);
      outPos += b.length;
      continue;
    }

    const N = splitRawLines(rawBuf, rc.oldStart, rc.oldEnd, true);
    const M = splitRawLines(rawBuf, rc.newStart, rc.newEnd, false);
    const sA = lineStartsA, eA = lineEndsA;
    const sB = lineStartsB, eB = lineEndsB;

    let prefix = 0;
    while (prefix < N && prefix < M && bytesEqual(rawBuf, sA[prefix], eA[prefix], sB[prefix], eB[prefix])) prefix++;
    let suffix = 0;
    while (suffix < N - prefix && suffix < M - prefix && bytesEqual(rawBuf, sA[N - 1 - suffix], eA[N - 1 - suffix], sB[M - 1 - suffix], eB[M - 1 - suffix])) suffix++;

    const n = N - prefix - suffix;
    const m = M - prefix - suffix;

    let changes: number[];
    let deleted: number;
    let inserted: number;

    if (n === 0 && m === 0) {
      writeAscii(`"makefun-diff/1 old=${N} new=${M} hunks=0 deleted=0 inserted=0\\n"`);
      continue;
    } else if (n === 0 || m === 0) {
      changes = [prefix, prefix, n, m];
      deleted = n;
      inserted = m;
    } else {
      ensureHT((n + m) * 2 + 16);
      curStamp++;
      if (curStamp === 0) { htStamp.fill(0); curStamp = 1; }
      const mask = htCap - 1;
      let nextId = 1;

      if (aIdsBuf.length < n) aIdsBuf = new Int32Array(Math.max(n, aIdsBuf.length * 2));
      if (bIdsBuf.length < m) bIdsBuf = new Int32Array(Math.max(m, bIdsBuf.length * 2));
      const aIds = aIdsBuf;
      for (let i = 0; i < n; i++) {
        const s = sA[prefix + i], e = eA[prefix + i];
        const h = hashLine(rawBuf, s, e);
        let slot = h & mask;
        while (htStamp[slot] === curStamp) {
          if (htHash[slot] === h && bytesEqual(rawBuf, htStart[slot], htEnd[slot], s, e)) break;
          slot = (slot + 1) & mask;
        }
        if (htStamp[slot] !== curStamp) {
          htStamp[slot] = curStamp;
          htHash[slot] = h;
          htStart[slot] = s;
          htEnd[slot] = e;
          htId[slot] = nextId++;
        }
        aIds[i] = htId[slot];
      }

      const bIds = bIdsBuf;
      for (let i = 0; i < m; i++) {
        const s = sB[prefix + i], e = eB[prefix + i];
        const h = hashLine(rawBuf, s, e);
        let slot = h & mask;
        while (htStamp[slot] === curStamp) {
          if (htHash[slot] === h && bytesEqual(rawBuf, htStart[slot], htEnd[slot], s, e)) break;
          slot = (slot + 1) & mask;
        }
        if (htStamp[slot] !== curStamp) {
          htStamp[slot] = curStamp;
          htHash[slot] = h;
          htStart[slot] = s;
          htEnd[slot] = e;
          htId[slot] = nextId++;
        }
        bIds[i] = htId[slot];
      }

      const res = myersDiffIds(aIds, 0, n, bIds, 0, m, prefix, nextId - 1);
      changes = res.changes;
      deleted = res.deleted;
      inserted = res.inserted;
    }

    // Group changes into hunks
    const nCh = changes.length >> 2;
    const hunkRanges: number[] = [];
    let hStart = 0;
    for (let i = 1; i < nCh; i++) {
      const prevEndO = changes[(i - 1) * 4] + changes[(i - 1) * 4 + 2];
      const curO = changes[i * 4];
      if (curO - prevEndO > 2 * CONTEXT) {
        hunkRanges.push(hStart, i);
        hStart = i;
      }
    }
    if (nCh > 0) hunkRanges.push(hStart, nCh);

    const nHunks = hunkRanges.length >> 1;
    writeAscii(`"makefun-diff/1 old=${N} new=${M} hunks=${nHunks} deleted=${deleted} inserted=${inserted}\\n`);
    for (let hi = 0; hi < hunkRanges.length; hi += 2) {
      const c0 = hunkRanges[hi];
      const c1 = hunkRanges[hi + 1];
      const firstO = changes[c0 * 4];
      const firstP = changes[c0 * 4 + 1];
      const lastO = changes[(c1 - 1) * 4];
      const lastP = changes[(c1 - 1) * 4 + 1];
      const lastDels = changes[(c1 - 1) * 4 + 2];
      const lastIns = changes[(c1 - 1) * 4 + 3];

      const oldStart = firstO > CONTEXT ? firstO - CONTEXT : 0;
      const newStart = firstP - (firstO - oldStart);
      const remAfter = N - (lastO + lastDels);
      const after = remAfter < CONTEXT ? remAfter : CONTEXT;
      const oldEnd = lastO + lastDels + after;
      const newEnd = lastP + lastIns + after;
      writeAscii(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\\n`);

      let at = oldStart;
      for (let k = c0; k < c1; k++) {
        const co = changes[k * 4];
        const cp = changes[k * 4 + 1];
        const cd = changes[k * 4 + 2];
        const ciCnt = changes[k * 4 + 3];
        for (; at < co; at++) writeRawLine(rawBuf, 61, sA[at], eA[at]); // '='
        for (let j = 0; j < cd; j++) writeRawLine(rawBuf, 45, sA[co + j], eA[co + j]); // '-'
        for (let j = 0; j < ciCnt; j++) writeRawLine(rawBuf, 43, sB[cp + j], eB[cp + j]); // '+'
        at = co + cd;
      }
      for (; at < oldEnd; at++) writeRawLine(rawBuf, 61, sA[at], eA[at]);
    }
    ensureOut(2);
    outBuf[outPos++] = 34; // '"'
  }
  ensureOut(2);
  outBuf[outPos++] = 93; // ']'
  writeFileSync(join(OUTPUT_DIR, 'answers.json'), outBuf.subarray(0, outPos));
}
