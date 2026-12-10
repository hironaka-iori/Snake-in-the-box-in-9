# C: NRPA and nested Monte-Carlo search on transition sequences (fresh starts)

Result: no 192, no 191. The best verified Q9 snake is **177 edges** (`best177.txt`, checked by
`src/check.py 9`). Nothing reached 189, so `collect.py` found no 191 classes, new or archived.

## Method (`nrpa.c`, one binary)
- A snake is a flip sequence from vertex 0, with the first two flips fixed to coordinates 0 and 1.
  A move to w is legal if w is unvisited and not adjacent to any earlier path vertex
  (forbidden counters).
- Playout logit = policy weight + `GAMMA`·tightness + `BETA`·log(region).
  - tightness: the number of w's neighbours that are already blocked.
  - region: the size of the free region reachable from w after the move, computed by a bitset
    flood fill.
- Dead-end pruning: a move into a vertex with no onward move is dropped while another move exists.
- Policy codes (`-c`):
  - 0: (vertex, dir)
  - 1: (last K flips, dir), hashed
  - 2: (vertex, last flip, dir), hashed
  - 3: (vertex, dir) plus (last K flips, dir)
- NRPA follows Rosin: level L, N iterations (`-i`), alpha 1. Adaptation computes its gradient
  from the policy before the update.
- `-m 1` switches to NMCS (Cazenave), using the same biased playout and a zero policy.
- Every snake of at least `-r` edges is logged once per class (`SNAKE` lines).
- `run.sh` / `run_nm.sh` loop with fresh seeds and append to their logs, so a restart resumes.
- `collect.py` checks the logged snakes, canonicalises them and compares them with
  `work/bank9.json`.
- The NRPA papers (Cazenave/Edelkamp, AAAI 2023) were not reachable from this container
  (DNS failure), so the paper-specific code designs were not checked.

## Calibration
| cube | method | result |
|---|---|---|
| Q7 | NRPA L3 / L4, no bias | best 48 (opt 50) |
| Q7 | NMCS L2, gamma 1.5, beta 3 | 50 in 81 of 1394 runs (60 s), verified |
| Q8 | NRPA L3, no bias | 82-91 |
| Q8 | NRPA L3, gamma 1.5 | 86-92 |
| Q8 | NRPA L3, gamma 1.5, beta 3 | 89-94 |
| Q8 | NRPA L4 (1e8 playouts, 13 min), gamma 1.5 | 94 (code 0), 92 (code 3) |
| Q8 | NMCS L2, gamma 1.5, beta 3 | 95 in 1 of 319 runs (180 s); 3 distinct 95 classes logged, verified (`q8_95.txt`) |

Tightness is the single most useful feature: at Q9 NRPA L2 it lifts the mean from 135 to 155.
The region bias adds about 5 more, at roughly 10 times the playout cost.

## Q9 main runs (4 cores, about 100 min in total)
| config | runs | min / median / max |
|---|---|---|
| NRPA L3, code 0, gamma 1.5 | 38 | 159 / 165 / 171 |
| NRPA L3, code 3, gamma 1.5 | 36 | 160 / 166 / 175 |
| NRPA L3, code 0, gamma 1.5, beta 3 | 28 | 165 / 169 / **177** |
| NRPA L3, code 3, gamma 1.5, beta 3 | 8 | 166 / 170 / 174 |
| NRPA L3, code 0, gamma 1.5, beta 6 | 5 | 168 / 173 / 174 |
| NRPA L4 i100, gamma 1.5 (30 min run) | 1 | 171 |
| NRPA L4 i30 / i50, beta 3 | 3 / 2 | up to 172 / 175 |
| NRPA L5 i16, beta 3 | 2 | up to 172 |
| NMCS L2 / L3, gamma 1.5, beta 3 | 7 / 5 | up to 167 / 174 |

## Assessment
- From-scratch policy search plateaus at about 170-177 in Q9, 14 or more edges below the bank's
  191s. Extra nesting (L4, L5) did not raise the plateau within these budgets.
- The method does not reach the 191 basins at all, so it cannot yet test for new basins.
- Not recommended for a 20-machine scale-up in this form.
- If pursued, the most plausible upgrade is seeding the NRPA policy, or the NMCS prefix, from
  structured partial snakes, but that is no longer a fresh start.

## Follow-up: open facet-fixed 192 instances from B, rerun at 3600 s (`face_long.py`)
- B's model (`../B/qsat.py` solve, CaDiCaL), target 192 edges, 3600 s limit, 4 in parallel.
- At rerun time B's `logs/face_192.txt` had 2356 of 2358 lines: 6 TIMEOUT (at 300 s) and 2 never run.
- All 8 open instances are **UNSAT**, in 211-1843 s each (`logs/face_192_long.txt`):
  127:8:1, 129:8:0, 130:6:0, 128:6:1, 130:8:0, 129:8:1, 130:6:1, 130:8:1.
- Together with B's 2350 UNSAT lines, every one of the 2358 facet-fixed instances is UNSAT.
  So no 192-edge snake agrees with any archived 191 on a whole facet, in any axis and on
  either side.

## Follow-up: shadow radius 3 (B's `shadow_sat.py 192 3 1200 W 40`), shards 4-7 of 40
- 120 instances: 114 UNSAT, 6 TIMEOUT at 1200 s, 0 SAT.
  - Timeouts: 22:7, 58:5, 53:7, 80:7, 129:6, 124:8. Their shadows are 184-190.
- Times: median 471 s, mean 529 s; the slowest UNSAT took 1191 s. Total 63,457 CPU-s.
- Larger shadows take longer.
- Log: `logs/shadow_192_3_shards4-7.txt` (a copy of B's log lines for these shards).
