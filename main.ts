// Nonogram solver — written from first principles for make.fun
// "Build the best nonogram solver, 2 December 2026" (nonogram-solver-01).
//
// Method: exact DP line solving, incremental propagation to a fixed point,
// full single-cell probing (try each unknown cell both ways; a value that
// contradicts forces the other), and deterministic depth-first search that
// branches on the most constrained unknown cell. All work is budgeted by
// counted line solves, never by the clock, so two runs write byte-identical
// outputs. No dependencies, node builtins only.
//
// Input:  MAKEFUN_INPUT_DIR (default /input), one <id>/puzzle.txt per set.
// Output: MAKEFUN_OUTPUT_DIR (default /output), one <id>/solution.txt per
//         set: H lines of exactly W '#' / '.' cells. Unsolved puzzles get
//         the best partial grid found (unknown cells '.').
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// Work budgets, counted in line solves (never by the clock).
const GLOBAL_LIMIT = 600000;
function puzzleLimit(p) {
  const s = Math.max(p.width, p.height);
  if (s <= 30) return 250000;
  if (s <= 50) return 350000;
  return 60000;
}

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  // An empty line's clue is written "0".
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width, height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

class Solver {
  constructor(p, shared, limit) {
    this.W = p.width; this.H = p.height;
    this.rowClues = p.rows; this.colClues = p.cols;
    this.grid = new Int8Array(this.W * this.H).fill(-1); // -1 unknown, 0 empty, 1 filled
    this.shared = shared; // { used, limit }: line solves used across the whole set
    this.puzzleStart = shared.used;
    this.puzzleLimit = limit;
    this.overBudget = false;
    const L = Math.max(this.W, this.H);
    const K = Math.max(...p.rows.map((c) => c.length), ...p.cols.map((c) => c.length), 1) + 1;
    this.fwd = new Uint8Array((L + 1) * (K + 1));
    this.bwd = new Uint8Array((L + 1) * (K + 1));
    this.line = new Int8Array(L);
    this.out = new Int8Array(L);
    this.diff = new Int16Array(L + 1);
    this.canFill = new Uint8Array(L);
    this.canEmpty = new Uint8Array(L);
    this.fillPS = new Int16Array(L + 1);
    this.dirtyR = new Uint8Array(this.H);
    this.dirtyC = new Uint8Array(this.W);
    this.changedIdx = new Int16Array(L);
  }

  // Exact DP line solve. cells: Int8Array of length L, -1/0/1. Writes the
  // forced values into out (1/0/-1). Returns false on contradiction.
  // fwd[b][i]: the first b blocks fit in [0, i), every cell after the b-th
  // block's end (up to i-1) empty-able. bwd[b][i]: the last b blocks fit in
  // [i, L), every cell before the first of them (from i) empty-able. Block
  // transitions enforce the one empty gap cell on each side explicitly, so
  // no two blocks ever touch.
  lineSolve(cells, L, clues, out) {
    this.shared.used++;
    if (this.shared.used >= this.shared.limit || this.shared.used - this.puzzleStart >= this.puzzleLimit) {
      this.overBudget = true;
    }
    const k = clues.length;
    const fwd = this.fwd, bwd = this.bwd;
    const stride = L + 1;
    const fps = this.fillPS; // prefix sums of fillable cells (not forced empty)
    fps[0] = 0;
    for (let i = 0; i < L; i++) fps[i + 1] = fps[i] + (cells[i] !== 0 ? 1 : 0);
    fwd[0] = 1;
    for (let i = 1; i <= L; i++) fwd[i] = (fwd[i - 1] && cells[i - 1] !== 1) ? 1 : 0;
    for (let b = 1; b <= k; b++) {
      const base = b * stride, prev = (b - 1) * stride;
      fwd[base] = 0;
      const n = clues[b - 1];
      for (let i = 1; i <= L; i++) {
        let v = 0;
        if (fwd[base + i - 1] && cells[i - 1] !== 1) v = 1;
        else if (i >= n && fps[i] - fps[i - n] === n) {
          const pre = (i - n === 0) ? (b === 1)
            : (fwd[prev + i - n - 1] && cells[i - n - 1] !== 1);
          if (pre) v = 1;
        }
        fwd[base + i] = v;
      }
    }
    if (!fwd[k * stride + L]) return false;
    bwd[L] = 1;
    for (let i = L - 1; i >= 0; i--) bwd[i] = (bwd[i + 1] && cells[i] !== 1) ? 1 : 0;
    for (let b = 1; b <= k; b++) {
      const base = b * stride, prev = (b - 1) * stride;
      bwd[base + L] = 0;
      const n = clues[k - b];
      for (let i = L - 1; i >= 0; i--) {
        let v = 0;
        if (bwd[base + i + 1] && cells[i] !== 1) v = 1;
        else if (i + n <= L && fps[i + n] - fps[i] === n) {
          const suf = (i + n === L) ? (b === 1)
            : (bwd[prev + i + n + 1] && cells[i + n] !== 1);
          if (suf) v = 1;
        }
        bwd[base + i] = v;
      }
    }
    const canFill = this.canFill, canEmpty = this.canEmpty;
    canFill.fill(0); canEmpty.fill(0);
    for (let p = 0; p < L; p++) {
      for (let b = 0; b <= k; b++) {
        if (fwd[b * stride + p] && bwd[(k - b) * stride + p + 1]) { canEmpty[p] = 1; break; }
      }
    }
    const diff = this.diff;
    diff.fill(0);
    for (let b = 0; b < k; b++) {
      const n = clues[b];
      for (let s = 0; s + n <= L; s++) {
        const pre = (s === 0) ? (b === 0) : (fwd[b * stride + s - 1] && cells[s - 1] !== 1);
        if (!pre) continue;
        const suf = (s + n === L) ? (k - b - 1 === 0)
          : (bwd[(k - b - 1) * stride + s + n + 1] && cells[s + n] !== 1);
        if (!suf) continue;
        if (fps[s + n] - fps[s] === n) { diff[s]++; diff[s + n]--; }
      }
    }
    let run = 0;
    for (let p = 0; p < L; p++) { run += diff[p]; if (run > 0) canFill[p] = 1; }
    for (let p = 0; p < L; p++) {
      if (cells[p] !== -1) { out[p] = cells[p]; continue; }
      if (canFill[p] && !canEmpty[p]) out[p] = 1;
      else if (!canFill[p] && canEmpty[p]) out[p] = 0;
      else out[p] = -1;
    }
    return true;
  }

  // Solve row y; returns -1 on contradiction, else the number of newly
  // fixed cells (their positions in this.changedIdx).
  solveRow(y) {
    const W = this.W, g = this.grid;
    const line = this.line, out = this.out;
    for (let x = 0; x < W; x++) line[x] = g[y * W + x];
    if (!this.lineSolve(line, W, this.rowClues[y], out)) return -1;
    let n = 0;
    for (let x = 0; x < W; x++) {
      if (line[x] === -1 && out[x] !== -1) { g[y * W + x] = out[x]; this.changedIdx[n++] = x; }
    }
    return n;
  }
  solveCol(x) {
    const W = this.W, H = this.H, g = this.grid;
    const line = this.line, out = this.out;
    for (let y = 0; y < H; y++) line[y] = g[y * W + x];
    if (!this.lineSolve(line, H, this.colClues[x], out)) return -1;
    let n = 0;
    for (let y = 0; y < H; y++) {
      if (line[y] === -1 && out[y] !== -1) { g[y * W + x] = out[y]; this.changedIdx[n++] = y; }
    }
    return n;
  }

  // Propagate to a fixed point starting from the dirty sets in
  // this.dirtyR / this.dirtyC (1 = dirty). Returns 'solved' | 'stuck' |
  // 'contra'. A line is re-solved only when a cell crossing it changed.
  propagate() {
    const W = this.W, H = this.H;
    const dirtyR = this.dirtyR, dirtyC = this.dirtyC;
    for (;;) {
      let changed = false;
      for (let y = 0; y < H; y++) {
        if (!dirtyR[y]) continue;
        dirtyR[y] = 0;
        const r = this.solveRow(y);
        if (r < 0 || this.overBudget) return 'contra';
        if (r > 0) {
          changed = true;
          for (let i = 0; i < r; i++) dirtyC[this.changedIdx[i]] = 1;
        }
      }
      for (let x = 0; x < W; x++) {
        if (!dirtyC[x]) continue;
        dirtyC[x] = 0;
        const r = this.solveCol(x);
        if (r < 0 || this.overBudget) return 'contra';
        if (r > 0) {
          changed = true;
          for (let i = 0; i < r; i++) dirtyR[this.changedIdx[i]] = 1;
        }
      }
      if (!changed) break;
    }
    let unk = 0;
    for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === -1) unk++;
    return unk === 0 ? 'solved' : 'stuck';
  }

  // Trial: set cell (x, y) to v on a copy of the grid, propagate from that
  // cell's row and column only. Returns 'solved' | 'stuck' | 'contra'; on
  // 'solved' the solved grid is left in this.trialGrid.
  trial(x, y, v) {
    const saved = this.grid;
    const g = saved.slice();
    g[y * this.W + x] = v;
    this.grid = g;
    this.dirtyR.fill(0); this.dirtyC.fill(0);
    this.dirtyR[y] = 1; this.dirtyC[x] = 1;
    const r = this.propagate();
    if (r === 'solved') this.trialGrid = g;
    this.grid = saved;
    return r;
  }

  // Full single-cell probing to a fixed point: for every unknown cell, try
  // both values; a value that contradicts forces the other. Returns
  // 'solved' | 'stuck' | 'contra'.
  probe() {
    const W = this.W, H = this.H;
    for (;;) {
      let fixed = 0;
      for (let y = 0; y < H; y++) {
        for (let x = 0; x < W; x++) {
          if (this.overBudget) return 'contra';
          if (this.grid[y * W + x] !== -1) continue;
          const rF = this.trial(x, y, 1);
          if (this.overBudget) return 'contra';
          if (rF === 'solved') { this.grid = this.trialGrid; return 'solved'; }
          const rE = this.trial(x, y, 0);
          if (this.overBudget) return 'contra';
          if (rE === 'solved') { this.grid = this.trialGrid; return 'solved'; }
          if (rF === 'contra' && rE === 'contra') return 'contra';
          if (rF === 'contra' || rE === 'contra') {
            this.grid[y * W + x] = rF === 'contra' ? 0 : 1;
            fixed++;
            this.dirtyR.fill(0); this.dirtyC.fill(0);
            this.dirtyR[y] = 1; this.dirtyC[x] = 1;
            const pr = this.propagate();
            if (pr === 'contra') return 'contra';
            if (pr === 'solved') return 'solved';
          }
        }
      }
      if (fixed === 0) break;
    }
    let unk = 0;
    for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === -1) unk++;
    return unk === 0 ? 'solved' : 'stuck';
  }

  // The first unknown cell of the line (row or column) with the fewest
  // unknown cells. Deterministic.
  pickCell() {
    const W = this.W, H = this.H, g = this.grid;
    let best = null;
    for (let y = 0; y < H; y++) {
      let unk = 0, fx = -1;
      for (let x = 0; x < W; x++) if (g[y * W + x] === -1) { unk++; if (fx < 0) fx = x; }
      if (unk > 0 && (!best || unk < best.unk)) best = { unk, x: fx, y };
      if (best && best.unk === 1) break;
    }
    for (let x = 0; x < W; x++) {
      let unk = 0, fy = -1;
      for (let y = 0; y < H; y++) if (g[y * W + x] === -1) { unk++; if (fy < 0) fy = y; }
      if (unk > 0 && (!best || unk < best.unk)) best = { unk, x, y: fy };
      if (best && best.unk === 1) break;
    }
    return best;
  }

  // Depth-first search with probing at every node. Callers set
  // this.dirtyR / this.dirtyC to the lines that may have changed before
  // calling (all lines at the root, just the guessed cell's row and column
  // in a branch). Returns the solved grid or null.
  search() {
    if (this.overBudget) return null;
    let st = this.propagate();
    if (st === 'solved') return this.grid;
    if (st === 'contra' || this.overBudget) return null;
    st = this.probe();
    if (st === 'solved') return this.grid;
    if (st === 'contra' || this.overBudget) return null;
    const cell = this.pickCell();
    if (!cell) return this.grid;
    for (const v of [1, 0]) {
      const saved = this.grid;
      this.grid = saved.slice();
      this.grid[cell.y * this.W + cell.x] = v;
      this.dirtyR.fill(0); this.dirtyC.fill(0);
      this.dirtyR[cell.y] = 1; this.dirtyC[cell.x] = 1;
      const r = this.search();
      if (r) return r;
      this.grid = saved;
      if (this.overBudget) return null;
    }
    return null;
  }
}

function gridText(p, grid) {
  const out = [];
  for (let y = 0; y < p.height; y++) {
    let s = '';
    for (let x = 0; x < p.width; x++) s += grid[y * p.width + x] === 1 ? '#' : '.';
    out.push(s);
  }
  return out.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const shared = { used: 0, limit: GLOBAL_LIMIT };
for (const id of readdirSync(I).sort()) {
  const p = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const s = new Solver(p, shared, puzzleLimit(p));
  s.dirtyR.fill(1); s.dirtyC.fill(1);
  const solved = s.search();
  const grid = solved ?? s.grid;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(p, grid));
}
