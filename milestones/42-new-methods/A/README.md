# A: higher-order (non-involutive) screw symmetry

Idea: snakes whose transition sequence is screw-periodic under an automorphism g(x) = P(x) ^ mask
of Q9 of order K >= 3: v_{p+m} = g(v_p), i.e. t_{p+m} = pi(t_p) (Wynn-style "permuted copies of an
initial transition sequence", arXiv 1201.1647, used there for coils). Only involutions had been
tried in milestone 40.

## Bank check (bankscrew.py, bankscrew_noninv.py)
For each of the 131 archived 191s, longest stretch where t_{p+m} = pi(t_p) for one injective map pi:
- any pi: 94 transitions at shift m = 96 (the known involution / two-halves structure);
- pi NOT an involution: at most 21 transitions (median far lower).
So order >= 3 screw structure is absent from the bank, i.e. a genuinely different basin.

## Tools
- `cases.py`: classes of g up to conjugacy fixing 0 (cycle type of P, per-cycle mask necklace).
  Q9: 1516 classes, 1451 of order >= 3.
- `screwsat.py` + `drive.py`: exact CNF (cadical) for a snake v_0..v_N with v_{im+j} = g^i(v_j),
  v_0 = 0. Induced path <=> every vertex used at most once and every used vertex has <= 2 used
  neighbours (<= 1 at the ends). Sweeps all classes and all m in a range; resumable jsonl logs.
- `screwann.c`: annealer on the quotient word (conflict count). Too weak: fails even with no
  symmetry in Q8 at 80 edges, so its results say nothing about the structure. Abandoned.
- `orbsnake.c`: soft-symmetry snakepit annealing for g of ANY order (generalises symdef):
  energy beta*(c-1) - |S| + mu*|{x in S: g(x) not in S}|, cube surgery on the whole g-orbit of the
  subcube, refill by whole g-orbits, then <= NS asymmetric single vertices (connectors).
  `orbloop.sh W SECS`: fleet worker over random order >= 3 classes.

## Results (session end, 10 Dec 03:25 UTC). No 192 was found, and no new 191.
- Q7 (exact SAT, all classes of order >= 3, at least 2 copies): no screw snake of 48 or 50 edges.
  Instances: 48 edges, 1885 UNSAT, 38 UNKNOWN at 30 s; 50 edges, 1967 UNSAT, 55 UNKNOWN at 20 s.
  46 edges is reached (check.py OK), for example perm 1,2,3,0,5,4,6 and m = 12. So screw periodicity
  of order >= 3 costs about 2-4 edges in Q7 against a(7) = 50.
- Q9, exact, N = 192, all 1451 classes of order >= 3, m <= 24 (at least 8 copies):
  5587 instances; 2797 trivially UNSAT, 2734 UNSAT, 56 UNKNOWN at 60 s (almost all K = 9 with m = 22 or 24).
  Of the 56, 27 were rerun with 300 s: 1 UNSAT, 26 still UNKNOWN. So no short-period screw 192
  exists, apart from the K = 9 instances that remain unresolved.
- Q9 orbsnake (soft symmetry, order >= 3), 18 runs of 10-15 min: best states had 182 vertices in
  2 components (K = 4: 2_2_2 plus mask) and 168 vertices as one path (K = 6). No single path reached
  187 edges, so nothing was written.
  The bottleneck is joining the K orbit-copies, which needs K-1 asymmetric connectors.
- Q8 check: orbsnake with K = 4 gave 94 edges in 30 s (record 98).

## Follow-up exact sweep (10 Dec 03:30-06:15 UTC), N = 192. Nothing was SAT.
- The unresolved m <= 24 instances (55 in total: 26 still UNKNOWN at 300 s, 29 never rerun),
  rerun at 1800 s: all 26 of the first group are UNSAT, and 9 more are UNSAT; 20 were not run before
  the stop. So the m <= 24 sweep is 5566 UNSAT and 20 UNKNOWN (K = 9, m = 24) out of 5587.
- m = 25..48, all classes of order >= 3, 600 s per instance, ordered by m: 249 of 20792 instances
  done, all at m = 25: 135 trivially UNSAT, 80 UNSAT, 34 UNKNOWN. The rest was not run; at this pace
  the full m <= 48 range needs a fleet (about 20 machines x 1 day).
