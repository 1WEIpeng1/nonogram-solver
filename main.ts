// Nonogram solver: exact line solving (forward/backward DP) to a fixed point,
// full probing, and depth-first search with probing at deep nodes.
// Own implementation, written for the make.fun nonogram-solver-01 competition.
// Deterministic: every order is fixed, work is counted in line solves, no clock,
// no randomness, no environment reads. Node 22, plain JavaScript in a .ts file.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------- puzzle parsing ----------
function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

// ---------- exact line solving ----------
// Solve one line against its clue. `line` holds UNKNOWN/FILLED/EMPTY per cell.
// Writes the cells forced by every consistent placement into `out` and returns
// true, or false when no placement is consistent with the known cells.
// Forward table fwd[j][i]: blocks 0..j-1 fit in line[0..i).
// Backward table bwd[j][i]: blocks j..k-1 fit in line[i..L).
// A cell can be EMPTY iff some split (j blocks before, k-j after) allows it;
// it can be FILLED iff some block covers it with a fitting split around it.
function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  // Prefix counts of EMPTY / FILLED for O(1) range tests.
  const emptyBefore = new Int32Array(L + 1);
  const filledBefore = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;

  const W1 = L + 1;
  const fwd = new Uint8Array((k + 1) * W1);
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;

  const W2 = L + 2;
  const bwd = new Uint8Array((k + 1) * W2);
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        if (j === k - 1) ok = bwd[k * W2 + e] === 1;
        else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }

  // canEmpty[c]: some split leaves cell c empty.
  const canEmpty = new Uint8Array(L);
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  // fillMark: difference array of "some block covers this cell" over all fitting placements.
  const fillMark = new Int32Array(L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// ---------- propagation to a fixed point ----------
// `work` counts line solves; stops with 'stuck' when the budget is spent.
// dirtyRows/dirtyCols seed which lines to (re)solve; null means all.
function propagate(puzzle, grid, budget, dirtyRows, dirtyCols) {
  const W = puzzle.width;
  const H = puzzle.height;
  const rowDirty = dirtyRows || new Uint8Array(H).fill(1);
  const colDirty = dirtyCols || new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  let work = 0;
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > budget) return { status: 'stuck', work };
      if (!solveLine(rowBuf, puzzle.rows[y], rowOut)) return { status: 'contradiction', work };
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > budget) return { status: 'stuck', work };
      if (!solveLine(colBuf, puzzle.cols[x], colOut)) return { status: 'contradiction', work };
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return { status: 'stuck', work };
  return { status: verify(puzzle, grid) ? 'solved' : 'contradiction', work };
}

function verify(puzzle, grid) {
  const W = puzzle.width;
  const H = puzzle.height;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  const lineClue = (cells) => {
    const out = [];
    let run = 0;
    for (const c of cells) {
      if (c === FILLED) run++;
      else if (run > 0) { out.push(run); run = 0; }
    }
    if (run > 0) out.push(run);
    return out;
  };
  for (let y = 0; y < H; y++) {
    if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), puzzle.rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const col = [];
    for (let y = 0; y < H; y++) col.push(grid[y * W + x]);
    if (!same(lineClue(col), puzzle.cols[x])) return false;
  }
  return true;
}

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// ---------- probing ----------
// Try every unknown cell both ways (set + propagate from that cell only).
// A value that contradicts is ruled out; cells both trials agree on are set.
// Repeats until a full pass moves nothing. Stops at the work budget.
function probe(puzzle, grid, budget) {
  let work = 0;
  const W = puzzle.width;
  const H = puzzle.height;
  let r = propagate(puzzle, grid, budget);
  work += r.work;
  if (r.status !== 'stuck' || work > budget) return { status: r.status, work };
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      const y = (cell / W) | 0;
      const x = cell % W;
      // Trial FILLED.
      const gA = grid.slice();
      gA[cell] = FILLED;
      const drA = new Uint8Array(H);
      const dcA = new Uint8Array(W);
      drA[y] = 1;
      dcA[x] = 1;
      const a = propagate(puzzle, gA, budget - work, drA, dcA);
      work += a.work;
      if (a.status === 'solved') { grid.set(gA); return { status: 'solved', work }; }
      if (work > budget) return { status: 'stuck', work };
      // Trial EMPTY.
      const gB = grid.slice();
      gB[cell] = EMPTY;
      const drB = new Uint8Array(H);
      const dcB = new Uint8Array(W);
      drB[y] = 1;
      dcB[x] = 1;
      const b = propagate(puzzle, gB, budget - work, drB, dcB);
      work += b.work;
      if (work > budget) return { status: 'stuck', work };
      if (a.status === 'contradiction' && b.status === 'contradiction') return { status: 'contradiction', work };
      if (b.status === 'solved' && a.status === 'contradiction') { grid.set(gB); return { status: 'solved', work }; }
      if (a.status === 'solved' && b.status === 'contradiction') { grid.set(gA); return { status: 'solved', work }; }
      let changed = false;
      if (a.status === 'contradiction') { grid.set(gB); changed = true; }
      else if (b.status === 'contradiction') { grid.set(gA); changed = true; }
      else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && gA[i] !== UNKNOWN && gA[i] === gB[i]) {
            grid[i] = gA[i];
            changed = true;
          }
        }
        if (changed) {
          const rr = propagate(puzzle, grid, budget - work);
          work += rr.work;
          if (rr.status !== 'stuck') return { status: rr.status, work };
          if (work > budget) return { status: 'stuck', work };
        }
      }
      if (changed) moved = true;
    }
  }
  return { status: 'stuck', work };
}

// ---------- search ----------
// Branch cell: the first unknown cell of the line (row or column) with the
// fewest unknown cells. FILLED is tried first (planted density is above 1/2).
function branchCell(puzzle, grid) {
  const W = puzzle.width;
  const H = puzzle.height;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
    }
    if (n > 0 && n < bestCount) { bestCount = n; best = first; }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
    }
    if (n > 0 && n < bestCount) { bestCount = n; best = first; }
  }
  return best;
}

// Depth-first search. At each node, propagate to a fixed point; when the
// unknown count is small, probe as well (cheap there, and it often finishes
// the puzzle). Work is counted in line solves and capped by `budget`.
function search(puzzle, grid, budget) {
  let work = 0;
  let out = false;
  let solved = null;
  const settle = (g) => {
    let r;
    if (countUnknown(g) <= PROBE_AT_NODE) {
      r = probe(puzzle, g, budget - work);
    } else {
      r = propagate(puzzle, g, budget - work);
    }
    work += r.work;
    if (work > budget) out = true;
    return r.status;
  };
  const visit = (g) => {
    if (out || solved) return;
    const status = settle(g);
    if (out || status === 'contradiction') return;
    if (status === 'solved') { solved = g; return; }
    const cell = branchCell(puzzle, g);
    if (cell < 0) return;
    for (const v of [FILLED, EMPTY]) {
      const next = g.slice();
      next[cell] = v;
      visit(next);
      if (out || solved) return;
    }
  };
  visit(grid);
  return { solved, work, complete: !out };
}

// Probe at a search node only once the grid is this close to done.
const PROBE_AT_NODE = 120;
// Full probing at the root only for puzzles up to this side length: on the
// medium puzzles it is what cracks them (44x43: 1874 unknowns -> 26), while
// on the 60+ puzzles it moves almost nothing and costs seconds.
const PROBE_AT_ROOT_MAX_SIDE = 55;

// Work budget for one puzzle, by size tier: generous for the small and
// medium puzzles (they finish), capped low for the 60+ puzzles (cell search
// does not crack them even at a much larger budget, so a token attempt only,
// keeping the whole set inside the 60 s wall).
function puzzleBudget(puzzle) {
  const side = Math.max(puzzle.width, puzzle.height);
  if (side <= 30) return 150000;
  if (side <= 55) return 250000;
  return 60000;
}

// ---------- solve one puzzle ----------
function solvePuzzle(puzzle) {
  const grid = new Int8Array(puzzle.width * puzzle.height);
  const budget = puzzleBudget(puzzle);
  let work = 0;
  let r = propagate(puzzle, grid, budget);
  work += r.work;
  if (r.status === 'solved') return { grid, solved: true, work };
  if (r.status === 'contradiction') return { grid, solved: false, work };
  if (Math.max(puzzle.width, puzzle.height) <= PROBE_AT_ROOT_MAX_SIDE && work < budget) {
    r = probe(puzzle, grid, budget - work);
    work += r.work;
    if (r.status === 'solved') return { grid, solved: true, work };
    if (r.status === 'contradiction') return { grid, solved: false, work };
  }
  const s = search(puzzle, grid, budget - work);
  work += s.work;
  if (s.solved) return { grid: s.solved, solved: true, work };
  return { grid, solved: false, work };
}

// ---------- main: one run over the whole set ----------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const { grid } = solvePuzzle(puzzle);
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
