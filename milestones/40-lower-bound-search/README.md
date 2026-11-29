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
