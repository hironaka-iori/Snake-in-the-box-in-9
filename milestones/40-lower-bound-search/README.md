# Lower-bound search 2: snakepit annealing with cube surgery

Goal: a 192-edge snake in Q9, using the snakepit/cube-surgery annealing method
(arXiv:2607.15270, as summarised second-hand; the paper itself was not reachable
from this container).

Status: in progress. Calibration running. Best so far: 190 edges (validated by `src/check.py`).

- `src/surgery.c`: annealer (build: `gcc -O3 -march=native -o bin/surgery src/surgery.c -lm`).
- `src/check.py`: independent snake checker. `src/canon.py`: canonical forms, class counts.
- `src/portfolio.sh`: runs parameter portfolios on several cores.
- `logs/`: run logs (BEST lines carry full vertex lists).
- `src/projlift.c`: annealing over contracted eight-dimensional projections, scored by the exact
  Round 286 lifting criterion (chord endpoints undoubled, alternate doubling in gaps, chord
  parity via face colouring). Every reported lift is rebuilt in Q9 and checked pairwise.
  Build: `gcc -O2 -o bin/projlift src/projlift.c -lm`.
- `src/projlns.c`: large-neighbourhood search on the same projections. A random window is
  rerouted by randomised DFS through unused Q8 vertices, every route is scored by the exact
  lift, and moves are accepted by Metropolis. Build: `gcc -O2 -o bin/projlns src/projlns.c -lm`.
- `src/projnbr.c`: exhaustive edit neighbourhood of a projection, made of corner flips,
  square insert/remove, and end extend or backbite at both ends, up to DEPTH edits. Every
  interval trimmed by at most TRIM vertices at each end is scored exactly. Any lift of at least
  REPORT edges is rebuilt in Q9 and checked. `src/nbr3.sh IDX` runs one farm machine's share
  (4 of 144 slices) of the radius-3 run.
- `src/onecross.c`: `projlns` with the one-crossing score m + 1 - W * (chords not straddling the
  best crossing position c). It searches for two induced Q8 paths that share one endpoint.
  Build: `gcc -O2 -o bin/onecross src/onecross.c -lm`. Run it with AX=8 and an init file of
  one-crossing bank snakes with the crossing coordinate moved to bit 8.
- `src/onecross_half.py`: CP-SAT model for one-crossing 192s. It keeps one half of a
  one-crossing 191 and asks for an induced Q8 path from the crossing vertex that avoids the
  kept half.

## Fleet status (29 Nov)

The surgery fleet (about 36 machines) and `projlift` both keep returning to the 131 archived
191-edge classes:
- Every 191 reported by the fleet and every local 191 (verified, canonical forms compared
  with `work/bank9.json`) is an archived class.
- `projlift` started from the bank at temperatures 0.25-0.6 for 60 s each produced about
  207,000 checked 191-edge lifts. All were archived classes and none was longer.
- From an empty path, `projlift` reaches only 134-150 edges in 60 s.

This agrees with Round 286: 191 is the exact ceiling over all lifts of archived projections,
so a 192 needs a new projected order in every coordinate.

## Projection neighbourhoods of the bank (29 Nov)

The inputs are the 131 archived 191s, projected along each of the 9 axes, which gives 1,179
(snake, axis) pairs. Each projection's best lift is computed exactly (Round 286 criterion).
No search below found a lift above 191.

| search | edits | trim per end | lift evaluations | best lift |
|---|---|---|---|---|
| projections only | 0 | 12 | all intervals | 191 |
| `projnbr` radius 2 | <= 2 | 3 | 1.09e9 | 191 |
| `projnbr` radius 3 | <= 3 | 1 | 6.77e10 | 191 (all 1,179 pairs) |

The radius-3 run was split into 144 slices: 52 ran on farm machines and the rest locally.
It reported no lift of 192 or more. Every one of the 1,179 pairs has best lift exactly 191, so
the archived 191s are local maxima of the projected lift at edit distance 3.

- `projlns`, started from 4 bank seeds, moves between 12 archived classes and finds nothing
  longer.
- `onecross_half.py` returned UNKNOWN within 120 s even on the control instance, so the
  one-crossing question (two Q8 snakes sharing an endpoint, with |A| + |B| = 191) is still
  open.
