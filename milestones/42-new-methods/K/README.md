# K: facet-return catalogue + exact assembly (Q9, target >= 192 edges)

Worker K (Dec 2026). Status: **in progress** (production pipeline `run.sh` running; results below are
updated as phases finish).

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

## Results

(in progress — see below once phases complete)
