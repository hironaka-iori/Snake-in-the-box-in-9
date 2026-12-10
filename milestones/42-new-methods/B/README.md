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
