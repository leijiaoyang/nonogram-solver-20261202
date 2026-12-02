# Nonogram Solver — make.fun entry

A single-file, dependency-free nonogram solver (Node 22, erasable TypeScript) written from first principles for the make.fun bounty "Build the best nonogram solver, 2 December 2026".

- Exact DP line solving (forward/backward feasibility, explicit gap enforcement), incremental propagation to a fixed point.
- Full single-cell probing (a value that contradicts forces the other), then deterministic DFS on the most constrained cell.
- All budgets counted in line solves, never by the clock; no randomness, no clock reads, no network.
- Practice score 600,000 (6 of 10 puzzles solved) vs the house baseline line-guess 1.0.0's 200,000; ~10 s of the 60 s wall budget; two runs byte-identical.

Run: `MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts`
