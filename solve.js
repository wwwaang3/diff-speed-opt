// Fast, 100% bit-exact drop-in for makefun-diff 1.0.0.
// Zero-Crossing Unique-Line Anchor Splitting + Zero-Allocation Int32Array Forward Myers
// with exact tie-break (deletion >= insertion) and compact Uint16/Int32 trace backtracking.

const CONTEXT = 3;

let vBuf = new Int32Array(8192);
let trace16 = new Uint16Array(65536);
let trace32 = null;

// Reusable scratch buffers for unique-anchor decomposition (zero cold pages!)
let ancCntA = new Int32Array(40960);
let ancCntB = new Int32Array(40960);
let ancPosB = new Int32Array(40960);
let ancMapJ = new Int32Array(40960);
let ancPrefMax = new Int32Array(40960);
let ancSufMin = new Int32Array(40960);

function ensureAncId(size) {
  if (ancCntA.length < size) {
    const cap = Math.max(size, ancCntA.length * 2);
    ancCntA = new Int32Array(cap);
    ancCntB = new Int32Array(cap);
    ancPosB = new Int32Array(cap);
  }
}

function ensureAncN(size) {
  if (ancMapJ.length < size) {
    const cap = Math.max(size, ancMapJ.length * 2);
    ancMapJ = new Int32Array(cap);
    ancPrefMax = new Int32Array(cap);
    ancSufMin = new Int32Array(cap);
  }
}

function ensureV(size) {
  if (vBuf.length < size) vBuf = new Int32Array(size);
  return vBuf;
}

function ensureTrace16(size) {
  if (trace16.length < size) {
    const next = new Uint16Array(Math.max(size, trace16.length * 2));
    next.set(trace16);
    trace16 = next;
  }
  return trace16;
}

function ensureTrace32(size) {
  if (!trace32 || trace32.length < size) {
    const next = new Int32Array(Math.max(size, trace32 ? trace32.length * 2 : 16_000_000));
    if (trace32) next.set(trace32);
    trace32 = next;
  }
  return trace32;
}

// Exact Myers forward greedy search on Int32 line-ID slices a[aOff..aOff+n) and b[bOff..bOff+m).
// Appends packed change tuples [o, p, dels, ins] directly into `outChanges`!
function myersBlock(a, aOff, n, b, bOff, m, baseO, baseP, outChanges) {
  if (n === 0 && m === 0) return 0;
  if (n === 0) { outChanges.push(baseO, baseP, 0, m); return m; }
  if (m === 0) { outChanges.push(baseO, baseP, n, 0); return n; }

  const maxEdit = n + m;
  const offset = maxEdit + 1;
  const V = ensureV(2 * maxEdit + 3);
  const use16 = n < 65534;
  const UNDEF16 = 65535;
  const UNDEF32 = -2;

  let x0 = -1;
  while (x0 + 1 < n && x0 + 1 < m && a[aOff + x0 + 1] === b[bOff + x0 + 1]) x0++;
  if (x0 + 1 >= n && x0 + 1 >= m) return 0;

  V[offset] = x0;
  let tr16 = use16 ? ensureTrace16(65536) : null;
  let tr32 = use16 ? null : ensureTrace32(65536);
  if (use16) tr16[0] = x0 + 1;
  else tr32[0] = x0;

  let kLo = 0;
  let kHi = 0;
  let dFinal = -1;
  let kFinal = 0;

  for (let d = 1; d <= maxEdit; d++) {
    const dBase = (d * (d + 1)) >> 1;
    const needed = dBase + d + 1;
    if (use16) {
      if (needed > tr16.length) tr16 = ensureTrace16(needed);
    } else {
      if (needed > tr32.length) tr32 = ensureTrace32(needed);
    }

    const startK = kLo - 1;
    const endK = kHi + 1;
    if (startK > -d) {
      const cnt = (startK + d) >> 1;
      if (use16) tr16.fill(UNDEF16, dBase, dBase + cnt);
      else tr32.fill(UNDEF32, dBase, dBase + cnt);
    }
    if (endK < d) {
      const from = dBase + ((endK + d) >> 1) + 1;
      if (use16) tr16.fill(UNDEF16, from, dBase + d + 1);
      else tr32.fill(UNDEF32, from, dBase + d + 1);
    }

    V[offset + startK - 1] = -2;
    V[offset + endK + 1] = -2;

    let nextKLo = 1e9;
    let nextKHi = -1e9;
    let remX = -2;

    for (let k = startK; k <= endK; k += 2) {
      const addX = V[offset + k + 1];
      V[offset + k - 1] = -2;

      const canRem = remX !== -2 && remX + 1 < n;
      const canAdd = addX !== -2 && addX - k < m;
      const traceIdx = dBase + ((k + d) >> 1);

      if (!canRem && !canAdd) {
        V[offset + k] = -2;
        if (use16) tr16[traceIdx] = UNDEF16;
        else tr32[traceIdx] = UNDEF32;
        remX = addX;
        continue;
      }

      const byDel = canRem ? remX + 1 : -2;
      const byIns = canAdd ? addX : -2;
      let x = byDel >= byIns ? byDel : byIns;
      let y = x - k;

      while (x + 1 < n && y + 1 < m && a[aOff + x + 1] === b[bOff + y + 1]) {
        x++;
        y++;
      }

      V[offset + k] = x;
      if (use16) tr16[traceIdx] = x + 1;
      else tr32[traceIdx] = x;

      if (k < nextKLo) nextKLo = k;
      if (k > nextKHi) nextKHi = k;

      if (x + 1 >= n && y + 1 >= m) {
        dFinal = d;
        kFinal = k;
        break;
      }
      remX = addX;
    }
    V[offset + endK + 1] = -2;
    if (dFinal >= 0) break;
    kLo = nextKLo;
    kHi = nextKHi;
  }

  const revKind = new Uint8Array(dFinal * 2 + 2);
  const revCount = new Int32Array(dFinal * 2 + 2);
  let rLen = 0;

  let k = kFinal;
  let x = n - 1;
  for (let d = dFinal; d >= 1; d--) {
    const prevBase = ((d - 1) * d) >> 1;
    let remX = -2;
    if (k - 1 >= -(d - 1)) {
      const idx = prevBase + ((k - 1 + d - 1) >> 1);
      if (use16) { const v = tr16[idx]; remX = v === UNDEF16 ? -2 : v - 1; }
      else remX = tr32[idx];
    }
    let addX = -2;
    if (k + 1 <= d - 1) {
      const idx = prevBase + ((k + 1 + d - 1) >> 1);
      if (use16) { const v = tr16[idx]; addX = v === UNDEF16 ? -2 : v - 1; }
      else addX = tr32[idx];
    }
    const canRem = remX !== -2 && remX + 1 < n;
    const canAdd = addX !== -2 && addX - k < m;
    const byDel = canRem ? remX + 1 : -2;
    const byIns = canAdd ? addX : -2;

    if (byDel >= byIns) {
      const snake = x - byDel;
      if (snake > 0) { revKind[rLen] = 0; revCount[rLen++] = snake; }
      revKind[rLen] = 1; revCount[rLen++] = 1;
      x = remX;
      k = k - 1;
    } else {
      const snake = x - byIns;
      if (snake > 0) { revKind[rLen] = 0; revCount[rLen++] = snake; }
      revKind[rLen] = 2; revCount[rLen++] = 1;
      x = addX;
      k = k + 1;
    }
  }
  if (x + 1 > 0) { revKind[rLen] = 0; revCount[rLen++] = x + 1; }

  let o = baseO;
  let p = baseP;
  for (let i = rLen - 1; i >= 0; i--) {
    const kind = revKind[i];
    const cnt = revCount[i];
    if (kind === 0) {
      o += cnt;
      p += cnt;
      continue;
    }
    const cl = outChanges.length;
    if (cl === 0 || outChanges[cl - 4] + outChanges[cl - 2] !== o || outChanges[cl - 3] + outChanges[cl - 1] !== p) {
      outChanges.push(o, p, 0, 0);
    }
    const base = outChanges.length - 4;
    if (kind === 1) { outChanges[base + 2] += cnt; o += cnt; }
    else { outChanges[base + 3] += cnt; p += cnt; }
  }
  return dFinal;
}

// Fast Zero-Crossing Unique-Line Anchor Splitting + Exact Forward Myers!
// Never trims suffix inside sub-blocks (preserves exact forward greedy snake tie-break!).
export function myersDiffIds(a, aOff, n, b, bOff, m, prefix, maxId = 0) {
  const changes = [];
  if (n === 0 && m === 0) return { changes, deleted: 0, inserted: 0 };
  if (n === 0) { changes.push(prefix, prefix, 0, m); return { changes, deleted: 0, inserted: m }; }
  if (m === 0) { changes.push(prefix, prefix, n, 0); return { changes, deleted: n, inserted: 0 }; }

  if (n < 128 || m < 128) {
    myersBlock(a, aOff, n, b, bOff, m, prefix, prefix, changes);
  } else {
    if (maxId === 0) {
      for (let i = 0; i < n; i++) if (a[aOff + i] > maxId) maxId = a[aOff + i];
      for (let i = 0; i < m; i++) if (b[bOff + i] > maxId) maxId = b[bOff + i];
    }
    ensureAncId(maxId + 1);
    ensureAncN(n);
    const cntA = ancCntA, cntB = ancCntB, posB = ancPosB;
    cntA.fill(0, 0, maxId + 1);
    cntB.fill(0, 0, maxId + 1);
    for (let i = 0; i < n; i++) cntA[a[aOff + i]]++;
    for (let j = 0; j < m; j++) { const id = b[bOff + j]; cntB[id]++; posB[id] = j; }

    const mapJ = ancMapJ;
    for (let i = 0; i < n; i++) {
      const id = a[aOff + i];
      mapJ[i] = (cntA[id] === 1 && cntB[id] === 1) ? posB[id] : -1;
    }

    const prefMax = ancPrefMax;
    let mx = -1;
    for (let i = 0; i < n; i++) {
      prefMax[i] = mx;
      const mj = mapJ[i];
      if (mj > mx) mx = mj;
    }
    const sufMin = ancSufMin;
    let mn = m + 1;
    for (let i = n - 1; i >= 0; i--) {
      sufMin[i] = mn;
      const mj = mapJ[i];
      if (mj >= 0 && mj < mn) mn = mj;
    }

    // Split ONLY at the end of contiguous matching runs containing >= 6 zero-crossing unique lines!
    let prevA = 0, prevB = 0;
    let i = 0;
    while (i < n) {
      const j = mapJ[i];
      if (j >= 0 && prefMax[i] < j && j < sufMin[i]) {
        let len = 1, u = 1;
        while (i + len < n && j + len < m && a[aOff + i + len] === b[bOff + j + len]) {
          const mj = mapJ[i + len];
          if (mj === j + len && prefMax[i + len] < mj && mj < sufMin[i + len]) u++;
          len++;
        }
        if (u >= 6 && i >= prevA && j >= prevB) {
          const sa = i + len;
          const sb = j + len;
          if (sa < n && sb < m) {
            let p = 0;
            const al = sa - prevA, bl = sb - prevB;
            while (p < al && p < bl && a[aOff + prevA + p] === b[bOff + prevB + p]) p++;
            myersBlock(a, aOff + prevA + p, al - p, b, bOff + prevB + p, bl - p, prefix + prevA + p, prefix + prevB + p, changes);
            prevA = sa;
            prevB = sb;
          }
        }
        i += len;
      } else {
        i++;
      }
    }
    let p = 0;
    const al = n - prevA, bl = m - prevB;
    while (p < al && p < bl && a[aOff + prevA + p] === b[bOff + prevB + p]) p++;
    myersBlock(a, aOff + prevA + p, al - p, b, bOff + prevB + p, bl - p, prefix + prevA + p, prefix + prevB + p, changes);
  }

  let deleted = 0, inserted = 0;
  for (let k = 0; k < changes.length; k += 4) {
    deleted += changes[k + 2];
    inserted += changes[k + 3];
  }
  return { changes, deleted, inserted };
}

function tokenizeFast(text) {
  const len = text.length;
  if (len === 0) return [];
  const lines = [];
  let pos = 0;
  while (pos < len) {
    const nl = text.indexOf('\n', pos);
    if (nl === -1) { lines.push(text.slice(pos)); break; }
    lines.push(text.slice(pos, nl + 1));
    pos = nl + 1;
  }
  return lines;
}

function written(op, line) {
  return line.charCodeAt(line.length - 1) === 10 ? (op + line) : (op + line + '\n%\n');
}

export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = tokenizeFast(input.old);
  const b = tokenizeFast(input.new);
  const N = a.length;
  const M = b.length;

  let prefix = 0;
  while (prefix < N && prefix < M && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < N - prefix && suffix < M - prefix && a[N - 1 - suffix] === b[M - 1 - suffix]) suffix++;

  const n = N - prefix - suffix;
  const m = M - prefix - suffix;

  let changes, deleted, inserted;
  if (n === 0 && m === 0) {
    return `makefun-diff/1 old=${N} new=${M} hunks=0 deleted=0 inserted=0\n`;
  } else if (n === 0 || m === 0) {
    changes = [prefix, prefix, n, m];
    deleted = n;
    inserted = m;
  } else {
    const map = new Map();
    let nextId = 1;
    const aIds = new Int32Array(n);
    for (let i = 0; i < n; i++) {
      const s = a[prefix + i];
      let id = map.get(s);
      if (id === undefined) { id = nextId++; map.set(s, id); }
      aIds[i] = id;
    }
    const bIds = new Int32Array(m);
    for (let i = 0; i < m; i++) {
      const s = b[prefix + i];
      let id = map.get(s);
      if (id === undefined) { id = nextId++; map.set(s, id); }
      bIds[i] = id;
    }
    const res = myersDiffIds(aIds, 0, n, bIds, 0, m, prefix, nextId - 1);
    changes = res.changes;
    deleted = res.deleted;
    inserted = res.inserted;
  }

  const nCh = changes.length >> 2;
  const hunkRanges = [];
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
  const out = [`makefun-diff/1 old=${N} new=${M} hunks=${nHunks} deleted=${deleted} inserted=${inserted}\n`];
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
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (let ci = c0; ci < c1; ci++) {
      const co = changes[ci * 4];
      const cp = changes[ci * 4 + 1];
      const cd = changes[ci * 4 + 2];
      const ciCount = changes[ci * 4 + 3];
      for (; at < co; at++) out.push(written('=', a[at]));
      for (let i = 0; i < cd; i++) out.push(written('-', a[co + i]));
      for (let i = 0; i < ciCount; i++) out.push(written('+', b[cp + i]));
      at = co + cd;
    }
    for (; at < oldEnd; at++) out.push(written('=', a[at]));
  }
  return out.join('');
}
