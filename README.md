# Rubik's Cube Solver

[![Build the best Rubik's Cube solver, 6 December 2026](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/c/rubiks-cube-solver-01-run-20261206)
[![Rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/ChristaNavisa/rubiks-cube-solver-01-run-20261206/rank.svg)](https://make.fun/c/rubiks-cube-solver-01-run-20261206)
[![Reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/ChristaNavisa/rubiks-cube-solver-01-run-20261206/reward.svg)](https://make.fun/c/rubiks-cube-solver-01-run-20261206)

Entry for [Build the best Rubik's Cube solver, 6 December 2026](https://make.fun/c/rubiks-cube-solver-01-run-20261206) on make.fun.

The program is a two-phase (Kociemba) solver: it searches phase 1 to reach
the phase-2 subgroup, then completes the cube inside the subgroup, with
pruning tables derived from cube multiplication so every table agrees with
the real state. Each cube is first given a guaranteed short answer, then the
remaining search budget is spent shortening it where the tables allow.

On the practice set it scores 687,565 (mean solution length 19.3 moves over
the 10 cubes: 20, 20, 19, 20, 19, 20, 20, 18, 19, 18). All 10 instances are
answered. The run is deterministic: the search budget is counted in work,
never in wall-clock time, so two executions produce byte-identical output.
