# I: exact cube-and-conquer search for reversal-symmetric snakes (192 / 193 edges)

Status: stopped 12 Dec 2026. No snake with 192+ edges was found. All UNSAT statements are CaDiCaL results (pysat
Cadical195) without proof certificates.

## Setting
A snake P with all 9 directions that is invariant under an automorphism g of Q9 has g = id or g
reversing P with g^2 = id (milestone 20, round 3). Up to conjugacy g = pi(x) ^ c is class (k, w):
k transpositions, flip weight w on fixed coordinates. 192 edges (193 vertices, fixed middle vertex)
needs w = 0; 193 edges (middle edge swapped by g) needs w = 1; k = 1..4. Eight classes.
Monotonicity: removing both end vertices keeps the symmetry, so a class-(k, w) snake of N edges
gives one of N - 2 edges. UNSAT at N therefore rules the class out at every N' >= N of the same
parity, and a (k,0) snake of 194+ edges would give a (k,0) snake of 192 edges.

Prior work (checked before starting): milestone 20 round 3 already built an exact orbit-variable
SAT model (`milestones/20-lower-bound-search/scripts/sym3.py`, `SymModel`), validated it in
Q5-Q7, and ran it monolithically in Q9: (1,0) UNSAT at 140, (2,w) UNKNOWN at 150/151, (3,w), (4,w)
SAT at 160/161 and UNKNOWN at 170 after 2 min; symmetric LNS reached 178. Nobody split the
192/193 instances. That is what this directory does.

## Class k = 1 (proof, independent of the solver)
For w = 0, g fixes only the middle vertex of P, so every other vertex has x0 != x1. That set is two
copies of Q7 (x0x1 = 01 and 10) with no edge between them, so each half of P minus the middle is a
snake in a Q7: N <= 2 (a(7) + 1) = 102. For w = 1 the only orbit {v, g v} that is an edge is the middle
edge, all other vertices have x0 != x1, and N <= 2 (a(7) + 1) + 1 = 103. (a(7) = 50.) So (1,0), (1,1) are
excluded at 192/193; the solver agrees (all cubes UNSAT in < 1 s).

## Methods tried
1. `possym.py`: pure positional encoding of the half path (transitions, coordinates, all pairwise
   Hamming >= 2 constraints including cross pairs v_i vs g(v_j)). Reproduces every Q6 symmetric
   maximum and the Q7 values (3,0): 48 SAT / 50 UNSAT, (2,1): 47 / 49 UNSAT, (1,0) 30 UNSAT,
   (1,1) 45 UNSAT. In Q9 it is much weaker than SymModel: (1,0) at 100 and 140 unresolved in 12 min.
   Not used further.
2. `hyb.py`: positional + vertex occupancy (y[i][v], degree <= 2, squares, optional Q4 <= 8).
   Q6/Q7 values reproduced (Q7 (3,0) 50 UNSAT in 99 s vs 206 s). In Q9 still weak: (4,0) at 150
   not found in 550 s (SymModel: 160 in <= 32 s). Not used further.
3. `cnc.py` (used): cube-and-conquer on SymModel. Cubes are the canonical half-path prefixes
   v_0 = 0, ..., v_p (centralizer symmetry breaking: pairs first touched in order, lower coordinate
   of a pair first, fixed coordinates first touched in order, the flip coordinate excluded for
   w = 1). Each cube assumes the orbits of v_0..v_p selected and the orbits of all non-path
   neighbours of v_0..v_{p-1} unselected. Prefixes that are already not induced (including against
   their g-image) are dropped. One persistent SymModel per worker (learned clauses and cycle cuts
   are globally valid and carried across cubes). One JSON line per cube; reruns skip logged cubes.

Validation of `cnc.py` (depth 4, all cubes), `logs/val/`: Q6 (3,0) 26 SAT, 28 all UNSAT; (2,1) 23
SAT, 25 all UNSAT; (2,0) 22 SAT, 24 all UNSAT; Q7 (3,0) 48 SAT, 50 all UNSAT; (2,1) 47 SAT, 49 all
UNSAT. These match milestone 20's brute-force / SAT values. Q9 positive control: (2,0) at 140 edges,
depth 6: 5 SAT cubes within the first 20 finished; all 5 snakes pass `check.py`
(`results/val_sym_k2w0_140.txt`).

## Reproduction
```
D=8 TL=300 milestones/42-new-methods/I/run_main.sh      # restart-safe; skips logged cubes
python3 milestones/42-new-methods/I/summ.py
```
Any SAT cube appends the path to `results/candidate<N>.txt`.

## Log
Results at 192 edges (w = 0) and 193 edges (w = 1), CaDiCaL via pysat, per-cube logs in `logs/main_*.jsonl`:

| class | N | depth | cubes | result | CPU s |
|---|---|---|---|---|---|
| (1,0) | 192 | 6 | 4 | all UNSAT (also proved above) | <1 |
| (1,1) | 193 | 6 | 17 | all UNSAT (also proved above) | <1 |
| (2,0) | 192 | 8 | 1535 | **all UNSAT** | 103 |
| (2,1) | 193 | 8 | 5767 | **all UNSAT** | 605 |
| (3,0) | 192 | 8 | 9872 | not resolved: 4 cubes run, all UNKNOWN at 300 s; 16 sampled cubes UNKNOWN at 120 s | - |
| (3,1) | 193 | 8 | 23747 | not run | - |
| (4,0) | 192 | 8 | 11811 | not run | - |
| (4,1) | 193 | 8 | 10196 | not run | - |

Cross-check of (2,0): with the prefix symmetry breaking switched off (`--nocanon`, only SymModel's own
"leave 0 along coordinate 0 or 1"), depth 5, all 3060 cubes UNSAT
(`logs/check_k2_e192_d5_nocanon.jsonl`). By monotonicity, there is no class-(2,0) snake with 192 or more
edges of even length, and no class-(2,1) snake with 193 or more edges of odd length (solver-level,
no certificates).

So any reversal-symmetric snake of 192 or 193 edges must be in class (3,0), (4,0), (3,1) or (4,1).

Cost of the k = 3, 4 classes: splitting one (3,0) depth-8 cube ([0,2,1,4,0,1,3,0]) by 4 more
transitions gives 177 subcubes. 114 of them were run at 60 s: 104 UNSAT (median about 15 s), 10 UNKNOWN
(`logs/sample_k3w0_split0.jsonl`). That is roughly 1 CPU-hour per depth-8 cube, if the sample is
typical, plus deeper splits for the UNKNOWN ones. That makes about 10^4 CPU-hours per class, far beyond
4 cores. This is an estimate from one cube, not a measured total.

Near the frontier the k = 2 classes are hard too. (2,0) at 170: of 8 depth-8 cubes, 6 UNKNOWN at 300 s
(`logs/ladder_k2_e170_d8.jsonl`). So the exact (2,w) maxima (between 140 and 192) were not determined.

As a SAT-finder, cube-and-conquer is weak here. (4,0) at 170, 36 shuffled depth-10 cubes at 60 s: all
UNKNOWN (`logs/hunt_test_k4_e170.jsonl`). Milestone 20's symmetric LNS reached 178 in this class.

Q5 cardinality cut: the largest induced linear forest has 8 vertices in Q4 and 16 in Q5
(`linforest.py`: 16 SAT, 17 UNSAT). That is exactly twice the Q4 bound, so a Q5 cut adds nothing.

## Assessment
Excluding a class is cheap when the target length is far above the class maximum ((1,w), (2,w)).
For the classes that reach 168-178 edges (milestone 20), 192 is close enough to the frontier that each
cube is hard. An exact answer for (3,w) or (4,w) would need a stronger model or a much larger
fleet: about 10^4 CPU-hours per class by the estimate above.
