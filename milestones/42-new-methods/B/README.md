# B: exact SAT decisions of structured families (Dec 2026)

Goal: decide exactly (SAT or UNSAT) whether a 192-edge snake exists inside structured
families, instead of running more heuristic search. Solver: CaDiCaL 2.1.3 (the external
binary, which has a hard `-t` limit) inside a CEGAR loop that adds lazy cycle cuts.

## Files
- `onecross_sat.py`: the full one-crossing model. A one-crossing snake in Q_n is two induced
  Q_{n-1} paths A and B that share the endpoint v and are otherwise disjoint (adjacency between
  them is allowed), so its length is |A|+|B|+1.
  - Symmetry normalisation: v=0, A starts with bit 0, B starts with bit 1, |A|=LA >= |B|.
  - Lex-leader constraints for the transpositions (i i+1), i>=2.
  - Degree and endpoint encoding; totalizer cardinality.
  - Static cuts: 4-cycles and Q3 6-cycles. Lazy cuts forbid every cycle component in A or B.
- `qsat.py`: a general Q_n snake model with partial fixing and an optional extra-clause hook,
  using the same cuts.
- `half_sat.py`: keeps one half of each one-crossing bank 191 (25 entries x 2 sides) and
  decides the other half exactly.
- `face_sat.py`: fixes a bank 191 on a whole facet {x_ax = t}, both the chosen and the unchosen
  vertices, and frees the opposite facet completely. Crossing count and crossing positions are
  free. 131 x 9 x 2 = 2358 instances.
- `shadow_sat.py`: the shadow neighbourhood. The shadow is the snake's projection along ax, taken
  as a set. The instance asks for a snake whose shadow differs from a bank snake's shadow in at
  most r points; lift order and crossings are free.
- `satcall.py`: the external CaDiCaL call. pysat's `interrupt()` never fires, because the
  solver holds the GIL, so the first timeouts were not enforced. That is fixed by this file.
- Results: `logs/`.

## Calibration
| instance | result | time |
|---|---|---|
| Q6 one-crossing, LA=13, LB>=12 (26 edges) | UNSAT | <1 s |
| Q6 one-crossing, LA=13, LB>=11 and LA=12, LB>=12 (25 edges) | SAT, check OK | <1 s |
| => max one-crossing snake in Q6 is 25 < a(6)=26 | | |
| Q7 one-crossing, LA=25, LB>=24 (50 edges = a(7)) | SAT, check OK | 31-54 s |
| Q7 one-crossing, LA=26, LB>=23 | UNSAT | 38-117 s |
| Q8 one-crossing, LA=50, LB>=47 and LA=49, LB>=48 (98 edges) | no answer after 66 min each (pysat run, killed) | |
| Q9 half_sat at target 191 (should re-find bank 191s) | SAT 191, check OK | 8-10 s |
| Q9 face_sat at target 191 | SAT 191 | 0.1-5 s |
| Q9 exact shadow (r=0) at target 191 | SAT 191 | 0.4 s |

## Real instances (target 192 edges)
Every SAT model is checked with `src/check.py`. **No 192 was found. No instance returned SAT.**

| family | instances | UNSAT | TIMEOUT | time per instance |
|---|---|---|---|---|
| full one-crossing Q9 (LA = 98, 97, 96; LB >= 191-LA) | 3 | 0 | 3 | 2700 s wall each, on a shared, overloaded CPU |
| one-crossing, one half of a bank 191 fixed (`half_sat`) | 50 | 50 | 0 | <= 19 s |
| one facet of a bank 191 fixed, other facet free (`face_sat`) | 2358 (2351 finished at report time) | 2346 | 5 at 300 s: 127:8:1 129:8:0 130:6:0 128:6:1 130:8:0; 7 not finished | mostly 0-20 s |
| shadow neighbourhood r=1 (`shadow_sat`) | 1179 | 1179 | 0 | <= 40 s |
| shadow neighbourhood r=2, sample of entries 0-1 | 16 | 15 | 1 (0:8, 150 s) | 18-111 s |

What follows from the UNSAT results:
- No one-crossing 192 keeps either half of any of the 25 one-crossing bank 191s. All 25 split 96 + 94.
- No 192 agrees with any of the 131 archived 191s on a whole facet, in any of the 9 axes and on
  either side. The exceptions are the instances listed as TIMEOUT in `logs/face_192.txt`.
- No 192 has a projection set (shadow, along any axis) within symmetric distance 1 of an archived
  191's shadow. This holds for every lift order and every crossing pattern.

## Hardness boundary (measured)
- The facet-fixed family (256 vertices fixed) solves in seconds. Freeing an extra Q6 inside the
  fixed facet (320 free), or fixing only a Q7 quarter (384 free), times out at 240 s even at
  target 191, where a solution is known to exist.
- Fixing the facet's chosen vertices only (as a subset, the rest free): timeout at 200 s.
- Shadow radius r: r=0 takes about 1 s, r=1 about 10 s, r=2 about 20-110 s, and r=4 times out
  at 150 s.
- The full one-crossing question is out of reach for this encoding: even Q8 (Q7 halves, 98)
  gave no answer in about 1 h.

## Worth scaling to about 20 machines
- Shadow radius 2 over all 1179 (snake, axis) pairs: about 1179 x 100 s, or about 33 CPU-hours.
  Radius 3 on a sample to see whether it stays under about 10 min. Command:
  `python3 shadow_sat.py 192 2 600 W NW`.
- The TIMEOUT facet instances, rerun with a longer limit.
- The full one-crossing question needs a stronger model (cube-and-conquer over A's first
  approximately 10 steps, plus a better connectivity encoding) before it is worth a fleet.

## Cube-and-conquer for the full one-crossing question (`onecross_cubes.py`, `onecross_shard.sh`)
- A cube fixes LA (98, 97 or 96) and the first KA+1 vertices of A and the first KB+1 vertices of B.
- Sym{2..7} is broken by the first-appearance order of coordinates in the concatenated prefix
  transitions, so the lex-leader constraints are off in this mode.
- Cube counts (all three LA values): K=2,2: 12; 3,3: 66; 4,4: 795; 5,5: 13806; 6,6: 341268;
  8,6: 9476205.
- Calibration on Q7 (OC_N=7, OC_LAS=26,25, OC_T=49, K=3,3, 44 cubes):
  - every LA=26 cube is UNSAT;
  - two LA=25 cubes are SAT, with 50-edge snakes that pass check;
  - no cube took more than 21 s.
  This agrees with the monolithic model.
- Q9, K=5,5: 4 random cubes (2201, 9325, 12513, 13144) all TIMEOUT at 1200 s
  (`logs/onecross_cubes/calib_N9_K5_5.txt`). That is at least 13806 x 20 min, more than 4,600
  CPU-hours, and it is not known whether any cube finishes at all. Fixing 5 steps of each
  ~95-step half barely constrains the problem.
  - Do not fleet this as it stands.
  - It needs a stronger model first, for example a counting bound on |A| + |B| inside
    subcubes, or a better connectivity encoding.

## Note: k-range shard mapping (fixed in 9a2456ac)
Before 9a2456ac, a run `shadow_sat.py L R TL W NW a:b` took the jobs whose index inside the range was
W mod NW. For 66:131 that is full-range shard (W + 34) mod 40 (66*9 = 594 = 34 mod 40); the commit
message of 9a2456ac says W+14, which is wrong. Result lines are keyed by tag, so they stay valid; the
r=4 sweep ends with a retag pass over every tag missing from the merged log.
