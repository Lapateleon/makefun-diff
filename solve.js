// Faster drop-in for makefun-diff 1.0.0: run(input) returns exactly the same
// patch string for every input, computed with a typed-array Myers search
// instead of the reference's per-state path objects.
//
// Equivalence with the reference (vendor/makefun-diff/index.js):
//  - Lines, prefix/suffix trimming and patch assembly follow the same rule.
//  - The middle search computes, for every d and diagonal k, the same furthest
//    x the reference's greedy Myers computes: the deletion candidate is
//    V[d-1][k-1] + 1, the insertion candidate is V[d-1][k+1]; the larger
//    pre-snake x wins and a tie goes to the deletion (in the reference's
//    oldPos terms: byDeletion = V[d-1][k-1] >= V[d-1][k+1] - 1 = byInsertion).
//    A candidate exists only when the reference's canRemove / canAdd hold:
//    deletion needs a reachable predecessor with x < N, insertion one with
//    y < M. Unreachable states are stored as -1, as the reference leaves its
//    bestPath slots undefined. The search stops at the first state, in the
//    same d-then-k order, whose snake reaches both ends.
//  - The winning path is recovered by walking the stored levels backwards,
//    re-deriving each level's choice with the same comparison; consecutive
//    segments of one kind merge, as the reference's addToPath merges them.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;
const KEEP = '=';
const DELETE = '-';
const INSERT = '+';

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const lines = [];
  let start = 0;
  for (;;) {
    const nl = text.indexOf('\n', start);
    if (nl === -1) break;
    lines.push(text.slice(start, nl + 1));
    start = nl + 1;
  }
  if (start < text.length) lines.push(text.slice(start));
  return lines;
}

/** Each line's 32-bit FNV-1a hash over its code units, newline included. */
function lineHashes(lines) {
  const out = new Int32Array(lines.length);
  for (let i = 0; i < lines.length; i++) {
    const s = lines[i];
    let h = 0x811c9dc5;
    for (let j = 0; j < s.length; j++) h = Math.imul(h ^ s.charCodeAt(j), 0x01000193);
    out[i] = h;
  }
  return out;
}

/**
 * The edit runs of a[a0 .. a0+N) into b[b0 .. b0+M), as [{ kind, count }] in
 * order, exactly the reference editRuns' runs for those slices. Comparisons
 * run on the lines' 32-bit FNV-1a hashes (HA/HB); a hash match is always
 * confirmed against the strings themselves, so results stay exact.
 * In the level arrays, diagonal k of level d sits at index i = k + d; the
 * deletion predecessor (d-1, k-1) is then at prev[i - 2] and the insertion
 * predecessor (d-1, k+1) at prev[i].
 */
function editRuns(a, b, HA, HB, a0, b0, N, M) {
  if (N === 0 && M === 0) return [];
  const levels = [];
  {
    let x = 0;
    while (x < N && x < M && HA[a0 + x] === HB[b0 + x] && a[a0 + x] === b[b0 + x]) x++;
    levels.push(new Int32Array([x]));
    if (x >= N && x >= M) return x > 0 ? [{ kind: KEEP, count: x }] : [];
  }
  let winD = -1;
  let winK = 0;
  for (let d = 1; d <= N + M && winD < 0; d++) {
    const prev = levels[d - 1];
    const cur = new Int32Array(2 * d + 1);
    levels.push(cur);
    const iMax = 2 * d;
    for (let i = 0, k = -d; i <= iMax; i += 2, k += 2) {
      // byDel / byIns are the reference's byDeletion / byInsertion (oldPos
      // terms); -2 marks a missing candidate, below any real one (>= -1).
      let byDel = -2;
      let delX = 0;
      if (i >= 2) {
        const px = prev[i - 2];
        if (px >= 0 && px < N) { byDel = px; delX = px + 1; }
      }
      let byIns = -2;
      let insX = 0;
      if (i < iMax) {
        const px = prev[i];
        if (px >= 0 && px - k - 1 < M) { byIns = px - 1; insX = px; }
      }
      if (byDel === -2 && byIns === -2) { cur[i] = -1; continue; }
      let x = byDel >= byIns ? delX : insX;
      let y = x - k;
      while (x < N && y < M && HA[a0 + x] === HB[b0 + y] && a[a0 + x] === b[b0 + y]) { x++; y++; }
      cur[i] = x;
      if (x >= N && y >= M) { winD = d; winK = k; break; }
    }
  }
  if (winD < 0) throw new Error('makefun-diff: the search ended without reaching both ends');

  // Backtrack from (winD, winK): segments in reverse order, then merged.
  const segs = []; // kind, count pairs pushed tail-first
  let k = winK;
  let x = levels[winD][winK + winD];
  for (let d = winD; d >= 1; d--) {
    const prev = levels[d - 1];
    const i = k + d;
    let byDel = -2;
    let delX = 0;
    if (i >= 2) {
      const px = prev[i - 2];
      if (px >= 0 && px < N) { byDel = px; delX = px + 1; }
    }
    let byIns = -2;
    let insX = 0;
    if (i < 2 * d) {
      const px = prev[i];
      if (px >= 0 && px - k - 1 < M) { byIns = px - 1; insX = px; }
    }
    let preX;
    let kind;
    if (byDel >= byIns) { preX = delX; kind = DELETE; k -= 1; }
    else { preX = insX; kind = INSERT; k += 1; }
    const snake = x - preX;
    if (snake > 0) segs.push(KEEP, snake);
    segs.push(kind, 1);
    x = prev[k + d - 1];
  }
  if (x > 0) segs.push(KEEP, x); // the d = 0 snake
  const runs = [];
  for (let i = segs.length - 2; i >= 0; i -= 2) {
    const kind = segs[i];
    const count = segs[i + 1];
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  }
  return runs;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? `${op}${line}` : `${op}${line}\n%\n`;
}

/** makefun-diff 1.0.0's answer for one case's input: the patch of input.old into input.new. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;

  const midN = n - suffix - prefix;
  const midM = m - suffix - prefix;
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  if (midN > 0 || midM > 0) {
    const mid = editRuns(a, b, lineHashes(a), lineHashes(b), prefix, prefix, midN, midM);
    for (const r of mid) runs.push(r);
  }
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written(KEEP, a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written(DELETE, a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written(INSERT, b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written(KEEP, a[at]));
  }
  return out.join('');
}
