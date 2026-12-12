# K: facet-return catalogue + exact assembly (Q9, target >= 192 edges)

Worker K (Dec 2026). Status: **paused** (2026-12-12 11:45 UTC, on request). Phases 1-2 complete, phase 3 partial.

## Definitions (exact)

Snake S = (s_0, ..., s_{N-1}) in Q9 (N = 192 vertices, 191 edges for bank snakes). Axis e in 0..8, side
s in {0,1}.

* **Native vertices**: snake vertices v with bit e of v equal to s (they lie in the Q8 facet "native").
  **O-runs** ("returns"): maximal index intervals [i, j] of S whose vertices all have bit e != s.
  **Native runs** ("connectors"): the maximal intervals with bit e == s (= O-runs of side 1-s; so the
  "inverse" direction of the task is simply the other side s).
* **Release set**: a set of index intervals of S (O-runs, optionally plus native runs). Released
  vertices are deleted; the union of released intervals is merged into maximal intervals
  ("pieces"). Every other vertex is **fixed**, and the fixed vertices keep their order.
  - interior piece [i, j] with 0 < i, j < N-1: fixed terminals s_{i-1}, s_{j+1};
  - end piece [0, j] or [i, N-1]: one fixed terminal, one free end.
* **Free vertices**: vertices not fixed whose fixed neighbours (in Q9, i.e. both facets, including
  the partner v ^ 2^e) are all terminals of pieces. A free vertex is NOT required to lie in the
  O-facet: new pieces may use either facet.
* **Class(S, release)**: all snakes that consist of the fixed vertices (unchanged) plus free
  vertices, i.e. the fixed part is kept and the pieces are replaced by arbitrary paths of free
  vertices, of any length, such that the whole is an induced path. The SAT engine (below) even allows
  the pieces to be re-paired (the fixed segments may be traversed in a different order), so its
  class is at least as large as this one.
* **Monotonicity** (used throughout): if release R is contained in release R', then
  Class(S, R) is contained in Class(S, R') (the old paths of R' \ R are valid choices). Hence
  "no snake of length >= 192 in Class(S, R')" settles every R contained in R'.
* **Parity**: Q9 is bipartite, so an interior piece changes length by an even amount; with only
  interior pieces the target 192 is equivalent to 193.

## Engines

1. `src/kcat.c` (catalogue + assembly, C, 512-bit bitsets). Input: fixed set, pieces, required
   total T of new piece lengths (= sum of current piece lengths + 192 - 191). For piece i the allowed
   set F_i = free vertices minus neighbours of other pieces' terminals.
   (a) exact max length of an induced terminal-to-terminal path in F_i (DFS, bound = vertices
   reachable from the current end avoiding the closed neighbourhood of the path); **region ceiling**
   = sum of maxima; if < T the instance is PRUNED (exact).
   (b) catalogue: all induced paths of piece i with length >= T - sum_{k!=i} max_k (the slack
   derived from the target), stored with vertex set and closed neighbourhood;
   (c) assembly: branch and bound over catalogue entries, pairwise vertex-disjoint and non-adjacent,
   total >= T. Results: PRUNED (ceiling < T), UNSAT (complete catalogues, no assembly), SAT
   (rebuilt snake verified), INCOMPLETE/TIMEOUT.
   Driver `src/q9multi.py`: O-runs i, j *interact* if, with both released, the free component reached
   from i's terminals meets the one reached from j's (terminals do not propagate). Non-interacting
   releases decompose into independent single releases, so only connected subsets of the
   interaction graph are run.
2. `src/ksat.py` (SAT assembly for large releases): engine `src/jrepair.py` = snapshot of worker J's
   `repair.py` (degree-2 "set" encoding on the free vertices, at least 193 - |fixed| free vertices,
   lazy blocking of cycles / wrong pairings; see J/README.md), with one crash fix (a candidate with
   more than 2 fixed neighbours is forbidden in the free-end branch). Release kinds:
   - `all`: all O-runs of (e, s) released at once (non-contiguous, up to 23 pieces);
   - `conn1` / `conn2`: `all` plus one / two native runs (connectors) of (e, s);
   - `two`: union of all O-runs of (e, s) and of (e2, s2).

## Calibration (known optima a(7) = 50, a(8) = 98)

* Identity (kcat): every single O-run of the Q7 50-edge and Q8 98-edge witnesses, released alone with
  target = current length, is re-found (SAT, verified); target +2 never SAT. (`src/selftest.py`)
* Damage recovery (kcat, `src/calib.py`): replace k O-runs of one (e, s) of the optimum by random
  shorter O-facet paths, release the same O-runs: Q7 k=2: 3/3 recover 50 and prove 51 impossible;
  Q8 k=3: 2/2 recover 98 and prove 99 impossible (about 60 s each: long returns make catalogues big).
* Damage recovery (SAT, all O-runs of (e, s), `src/calib_sat.py`): Q7 k=2 8/8, Q8 k=2 14/14,
  Q8 k=4 19/19 recover a(n) and prove a(n)+1 impossible (`logs/calib_damage_*.txt`).
  (The random damage generator often fails to produce a shorter replacement, hence many skipped
  trials; skipped trials are not counted.)
* Identity (SAT, Q9): releasing all O-runs of (e, s) with target = current length is SAT and
  re-verified (`logs/calib_identity_q9.txt`).

## Logs (restart-safe; reruns skip logged instances)

* `logs/multi/s{sid}.txt`: `e s k1,k2,.. RESULT ceil=C T=T secs` (kcat; sid = index in work/bank9.json)
* `logs/sat/s{sid}.txt`: `e s kind ks RESULT secs` (SAT)
* any >= 192 snake goes to `results/candidate192.txt` (verified by `is_snake`, re-check with check.py).

## Results (target 192 edges; bank = work/bank9.json, 131 snakes of 191 edges)

No snake with >= 192 edges has been found (`results/candidate192.txt` does not exist).

### Phase 1 — kcat catalogue + assembly (complete, all 131 snakes)
Releases: every single O-run of every (e, s), and every interacting pair of O-runs on (e, s) with
>= 10 O-runs ("heavy"); time limit 20 s per instance.

| size | PRUNED (ceiling < T) | UNSAT (exact assembly) | TIMEOUT |
|---|---|---|---|
| 1 | 26022 | 0 | 178 |
| 2 | 25343 | 2265 | 0 |

All 178 timeouts are single releases on the light axes (axis 5: 162 = the whole half-snake is one
end piece; axes 6/7/8: 6/4/6). Interpretation: for every single return (and every interacting pair
of returns on heavy axes) of every bank snake, the exact region ceiling or the exact assembly shows
that no re-routing of those returns alone (fixed part unchanged) gives >= 192.

### Phase 2 — SAT, all O-runs of (e, s) released at once (complete, 131 x 18 = 2358 instances)
Time limit 120 s (200 s for snake 0). UNSAT = no snake of >= 192 edges contains the fixed part
(all native runs of (e, s) in their order), even with re-pairing.

| axis e | UNSAT | TIMEOUT |
|---|---|---|
| 0 | 260 | 2 |
| 1 | 262 | 0 |
| 2 | 262 | 0 |
| 3 | 262 | 0 |
| 4 | 262 | 0 |
| 5 | 165 | 97 |
| 6 | 207 | 55 |
| 7 | 261 | 1 |
| 8 | 203 | 59 |

Total 2144 UNSAT, 214 TIMEOUT, 0 SAT. Per snake, number of the 18 (e, s) left open (timeouts):
0 for 11 snakes, 1 for 50, 2 for 51, 3 for 16, 4 for 1, 5 for 2.
By monotonicity every phase-1 instance of an UNSAT (e, s) is implied, and so is every release of
any subset of the returns of that (e, s) (in particular the log-style "release one or two returns"
instances). The axis-5 UNSAT instances say: keeping one half of the snake (one Q8 facet, ~96
vertices, a single native run) fixed, no completion in the rest of Q9 reaches 192.

### Phase 3 — all O-runs + one native connector (PAUSED 2026-12-12 11:45 UTC by request)
Release = all O-runs of (e, s) plus one native run k of (e, s); time limit 60 s. Restricted to heavy
(e, s) (>= 10 O-runs) whose phase-2 release was UNSAT (light ones almost all timed out: 148/156 in a
first sample, plus 8 UNSAT, kept in the logs).
Logged when paused: 7005 UNSAT, 310 TIMEOUT, 15 SKIP (release would free the whole snake), 0 SAT.
About 15.7k of the 21,493 tasks of the restricted list remained.

### Phase 4 — union of all O-runs of two (axis, side) (not started)
### Phase 5 — all O-runs + two native connectors (not started)

### Resuming
`cd milestones/42-new-methods/K && nohup ./run.sh &` (and `nohup ./autocommit.sh &` for hourly pushes).
Every phase skips instances already in `logs/multi` / `logs/sat`, so phases 1-2 pass in about 2 min
and phase 3 continues where it stopped; phases 4 and 5 follow.

### Caveats
* "UNSAT" relies on the correctness of the encoding (J's repair.py, calibrated by J and here on
  Q7/Q8 damage recovery and Q9 identity) and of the solver; no independent proof certificate (DRAT)
  was produced.
* TIMEOUT instances are open; they are not evidence either way.
