# I: exact cube-and-conquer search for reversal-symmetric snakes (192 / 193 edges)

Status: in progress (see "Log" below). All UNSAT statements are CaDiCaL results (pysat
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
