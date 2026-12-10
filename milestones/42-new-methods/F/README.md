# F: bank invariants and searches that forbid them

## Invariants of the archived 191s (stats.py, stats2.py, fib.py, invariants.txt)
Sort the 9 axes by how often the snake crosses them (transition counts).

- **Product structure, I1.** Every archived 191 is a "light/heavy" product:
  - 127 of the 131 classes are **Q5 x Q4**. The 4 least-crossed axes are crossed 19-24 times in total
    (coil: 2,4,8,8 = 22); the 5 heavy axes 26-44 each. The snake visits all 16 Q5-fibres
    (cosets of the heavy Q5) along a light-move word of 19-24 letters. Most fibres hold ONE
    segment of 12-14 vertices, i.e. a (near-)maximum Q5 snake (Q5 max = 14 vertices), and
    the longest heavy run is always 13 moves. A few hub fibres hold (7,1,1) or (8,1) pieces.
    Only 53 distinct light words (up to relabelling/reversal) occur in the bank.
  - The other 4 classes (bank indices 127-130) are **Q6 x Q3**: the 3 least-crossed axes are
    crossed 2+3+7 = 12 times. There are 8 Q6-fibres of 22-25 vertices (Q6 max snake = 27
    vertices), and all 4 share the single light word 010200001012.
- **Domination, I2.** In 127/131 classes, every non-snake vertex has a snake neighbour (no hole).
  The 4 Q6 x Q3 classes have 2-3 holes. Among the 192 non-bank 188-190 classes, 118 have no hole.
- Q7 / Q6 subcube max occupancy (55-57 / 28-31), endpoint parity, and the snakepit degree profile
  do not separate the bank from the non-bank 188-190s. Distances between ends are 3, 5 or 7 (parity forced).
- The non-bank 188-190s from the same annealers: 131 are Q5xQ4, 48 are Q6xQ3 and 13 are neither.
  So the product structure is a property of the whole annealing basin, not only of the 191s.
  Q6xQ3 is common at 190 (48 classes) but rare at 191 (4).

## Forced search (surgF.c, run.sh)
`surgery.c` plus the penalty GAMMA*max(0, L - (sum of the K smallest axis counts)).
BEST lines are written only when the penalty is zero.
Config K/L: A 4/36 and B 4/44 forbid both families. C 3/24 forbids any Q6xQ3 or Q5xQ4.
D 4/30 forbids Q5xQ4 but allows Q6xQ3. E 4/26 forbids only Q5xQ4, with the floor just above the bank range.
All other settings are as in the fleet's `plain` variant (10-min runs, b=4/5, T=0.65/0.90).

## Results (10 Dec, 01:38-03:58, 4 cores, 600 s runs; every BEST line checked by src/check.py 9, 0 failures)
| cfg | constraint | runs | best verified | structure of the best snakes |
|---|---|---|---|---|
| A | sum of 4 smallest >= 36 | 14 | 188 | mixed: one axis very heavy (48-53) and the rest spread out, or Q6xQ3 |
| B | sum of 4 smallest >= 44 | 5 | 184 (from END lines, below the -r 186 log threshold, so not written out or checked) | - |
| C | sum of 3 smallest >= 24 | 14 | 187 | one axis very heavy (49-54) |
| D | sum of 4 smallest >= 30 | 14 | 190 | non-product (1,8,10,19,20,20,27,31,54) and Q6xQ3 |
| E | sum of 4 smallest >= 26 | 9 | 190 | all top-5 are Q6xQ3 |

The unconstrained plain annealer in this repo reached 191 in 99 of 157 such 10-min runs (results/search_summary.txt).
**No 191 and no 192 appeared under any constraint.** Every logged snake (>= 185 edges) is a non-bank class, which is
automatic, since none satisfies the bank invariant.

## Interpretation (inference, not proof)
- Length is lost as soon as the Q5xQ4 product is forbidden: in the same 10-min budget the best drops from 191
  to 190 (E, D), 188 (A) and 187 (C). The annealer presses on the constraint boundary: the best A snakes have
  the sum of the 4 smallest axis counts at 36-42, against a floor of 36. When Q5xQ4 is forbidden it falls straight into Q6xQ3 (E).
- This explains the stickiness. A long snake in Q9 is assembled from near-maximum snakes in the fibres of
  a heavy subcube (Q5: 14 vertices, Q6: 27), joined by a short light word. Cube-surgery moves of dimension 2-4
  edit within fibres. They cannot change the light word without breaking several 13-14-vertex fibre snakes at
  once, so every fleet method keeps re-deriving the same 53 + 1 light words.
- A 192 inside Q5xQ4 needs 16 fibres averaging more than 12 vertices, with very few hub fibres. Outside the product families,
  only "one very heavy axis" snakes came within reach (190), which suggests a Q8 x Q1-like split. That case is the
  open one-crossing / two-facet question already listed in the brief.

## Exact SAT probe (prodsat.py): no result
Vertex-set SAT with degree constraints, lazy cycle cuts and a cap on light-axis crossings. It finds an optimal
Q7 snake (50 edges) in 40 s. In Q9, two runs: 193 vertices with <= 12 crossings on 3 light axes, and with <= 24 on 4. Both ran
niced for about 2 h, and the first SAT call never returned before `timeout` killed them, so no output. The Q9 vertex-set model is too weak
as it stands.

## Exact per-light-word SAT (wordsat.py, word_shard.sh, mkwords.py): NOT ready for the fleet
- `wordsat.py WORD V` fixes the light axes (0-3) and the word's light multigraph c. It requires exact
  per-Q4-edge crossing counts and exact per-fibre component counts, has an end at vertex 0, and removes cycles lazily.
  SAT: a snake with that light structure. UNSAT: none exists for c.
- `mkwords.py` writes words.txt: the 45 distinct bank multigraphs (from 52 bank words), then 6,496 radius-1
  edit neighbours. That is 6,541 classes up to the B4 action and reversal. The full word space (Q4 walks of 19-24 steps) is NOT
  enumerable; this is a restricted family.
- Timing (10 Dec, 04:01-04:23, 1 core each): bank word 0 at V=192 (191 edges), the soundness case that
  must be SAT; bank word 1 at V=192; bank word 0 at V=193. **All three were killed at 1300 s without an answer.**
  Even the known-SAT case does not solve, so the model is too weak as it stands. Don't shard it before it can at least re-find
  a bank 191 quickly. Possible fixes (untested): seed phases from the bank snake, add symmetry breaking on the heavy Q5,
  or use a segment-based model (precomputed Q5 snakes per fibre) instead of the vertex set.
