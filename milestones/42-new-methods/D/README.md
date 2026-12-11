# D: exact k-crossing assembly (half-fixed SAT)

Direction: build a Q9 snake that crosses x_a = c exactly k times from induced Q8 pieces in
the two facets, with exact SAT for the assembly.

## Model (`halfsat.py`)
A snake crossing axis a k times is k+1 induced Q8 paths alternating between the facets.
Projected to Q8, the facet-0 pieces form an induced linear forest F0 and the facet-1
pieces form another, F1. The two vertex sets meet exactly in the k crossing vertices.
Cross-facet adjacency in Q9 joins only copies of the same Q8 vertex. So the union is an
induced path iff:
- F1 is induced in Q8;
- every shared vertex has F0-degree at most 1;
- all Q9 degrees are 1 or 2, exactly two are 1, and there is no cycle.

`halfsat.py` fixes F0 (any number of pieces) and decides exactly whether some F1 gives
|V0| + |V1| >= target. k is not fixed: the solver chooses it as |V0 n V1|.

Encoding:
- CNF degree constraints;
- all Q8 4-cycles forbidden statically;
- exactly two ends, by a sequential counter;
- an incremental totalizer for |V1|.

Cycles, both inside facet 1 and through F0 pieces, are cut lazily with a clause over the
cycle's facet-1 variables. Solver: incremental CaDiCaL 1.9.5 (pysat).
- Calibration: from either half of bank #0 on axis 8 (k = 8), the archived 191 is recovered
  in 7-16 s.
- `--mindiff d` forces at least d of the old facet-1 vertices to change.

## Runs
- `sweep.py W TL KLIST` asks for a 192 that keeps one facet half of an archived 191. It
  covers each of the 131 archived 191s, each axis with crossing count k in KLIST, and both
  sides. Results are in `sweep_results.txt`. The run used TL = 300 s, or 400 s for the first
  k = 3 tasks.
- `walk.py SEED STEPS TL` is an exact plateau walk. At each step it fixes a random half and
  solves for a different other half (>= d vertices changed) with 190 or 191 edges. On every
  new class it runs the 192 query on the halves. The log is `walk_2.log`.

## Crossing statistics of the bank (per axis, 131 x 9 = 1179 pairs)
k = number of edges in direction a.

| k | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | >= 19 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| pairs | 25 | 88 | 22 | 104 | 23 | 24 | 88 | 91 | 52 | 3 | 659 |

Every archived 191 has an axis with k <= 4. Typical sizes of the two halves:
- k = 1, 3, 5: 95 / 97;
- k = 2, 4: 96 / 96;
- k = 7, 8, 9: mostly 93 / 99 or 92 / 100.

So the k = 7-9 sides are linear forests of up to 100 vertices, more than the 99 vertices of
a longest Q8 snake. The bank rarely uses k = 3, 5 or 6.

## Status (10 Dec, about 2.5 h, 4 cores): no 192
Best verified length is 191 (check.py). Every 191 the walk produced is an archived class
(src/canon.py comparison). Full numbers are in `summary.txt`.

### Sweep: can a 192 keep one facet half of an archived 191?
Each row is a (snake, axis, side) instance that keeps the facet-0 half F0 of an archived
191 and asks for |V1| = 193 - |V0| exactly.

| k on that axis | UNSAT | TIMEOUT | median UNSAT time |
|---|---|---|---|
| 3 | 3 | 2 (400 s) | 264 s |
| 5 | 45 | 1 | 120 s |
| 6 | 29 (sweep still running) | 0 | 51 s |
| 7 | 172 | 4 | 32 s |
| 9 | 104 | 0 | 23 s |

UNSAT is exact. No archived 191 extends to a 192 that keeps one whole facet half on these
353 instances; the other facet is re-solved completely, with any number of crossings.
- This neighbourhood frees about 92-100 vertices and changes the crossing pattern freely. It
  is far larger than window repair or radius-3 projection edits.
- Not covered: k = 2, 4 and 8, the remaining k = 3 and k = 6 instances, and the timeouts.
  `sweep.py` resumes where it stopped.
- The archived halves are rigid. In several instances, asking for another 191 with the
  same half and at least 3 changed facet-1 vertices was UNSAT.

### Walk
Over 63 steps (TL 200 s each), the walk visited:
- 6 archived 191 classes;
- 8 new 190 classes.

It ran 16 192 queries on halves of the new 190s: 15 were UNSAT and 1 timed out.

### What to scale
- Finish the sweep for k = 2, 4 and 8, which is about 570 instances at 20-300 s each.
- Run the walk with many seeds.

Both are embarrassingly parallel: one (idx, axis, side) per job, single-threaded CaDiCaL.
Expected value: an exact certificate that all archived 191s are maximal under half
replacement. A 192 would only come out of the sweep if one exists with an archived half.

## Cross-check with B, and the non-bank sweep (10 Dec, about 04:05)
- Cross-check: B's `face_sat.py` (B/logs/face_192.txt) ran the same bank half-fixed query
  on all 2358 instances. On the 356 instances both runs decided, the results agree (0
  disagreements). My 7 TIMEOUTs are UNSAT in B. I stopped my bank sweep: B's model, with
  static Q3 6-cycle cuts, is 10-100x faster.
- New: `nonbank_sweep.py` and `sweep_shard.sh W NW [TL]` run the same 192 query on
  non-bank 190 classes. The inputs are E/new190_canon.txt (122 classes) plus the new 190s
  from D's walk logs. Duplicates are removed by canonical class, which leaves 127 classes,
  x 9 axes x 2 sides = 2286 instances. The run uses B/qsat.py; most instances take 1-25 s.
  The log is logs/nonbank_W_of_NW.txt; a SAT line is also written to FOUND192.txt.

## Non-bank sweep results (10 Dec, 07:10)
- First set: 127 classes x 18 = 2286 instances, all done. 2285 UNSAT and 1 TIMEOUT at
  600 s (66:8:1, k=2), with no SAT.
- Extended set (inputs_ext.txt, 304 classes: 109 of 190, 175 of 189, 20 of 188): 483 of
  5472 done so far, 445 UNSAT and 38 TIMEOUT, no SAT. The timeouts are on axes with k = 1-5. The 190 instances average about
  90 s, so the rest needs about 10+ h on 4 cores. This is the part worth sharding:
  `sweep_shard.sh W NW 600 ext`.
- My first runtime estimate (about 55 min for 2286) was wrong. The measured rate is about
  10-20 instances per minute on 4 cores, and the 600 s timeouts dominate the time.

## Timeout reruns at 3600 s (`retime.py`, 10 Dec, finished 14:32)

The 60 TIMEOUT instances from the 600 s runs were rerun at 3600 s with 4 workers:
1 from v1 (66:8:1, k=2) and 59 from the local ext run (all 190-edge sources).
Log: `logs/retime_3600.txt`.

- 56 UNSAT, 4 TIMEOUT again, 0 SAT. No 192.
- Solve times of the UNSAT ones: 351 s to 2996 s, median about 900 s.
- v1/66:8:1 is UNSAT.
- Still TIMEOUT at 3600 s: ext/22:4:0 (k=1), ext/45:8:0, ext/46:8:0 and ext/47:8:1 (k=4).
- B's one-crossing solver was not used for the k=1 cases. It decides only snakes
  with exactly one crossing, while this query leaves k free, so an UNSAT from it
  would not close the instance.
