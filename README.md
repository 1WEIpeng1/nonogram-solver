# Nonogram Solver

A nonogram solver for the [make.fun](https://make.fun/bounty/nonogram-solver-01-run-20261202) bounty `nonogram-solver-01-run-20261202`.

Exact line solving (forward/backward DP) to a fixed point, full probing, and
depth-first search with probing at deep nodes. Deterministic: every order is
fixed, work is counted in line solves, no clock, no randomness.

Practice set: 6/10 solved (score 600,000), house baseline line-guess 1.0.0
scores 200,000 on the same set.
