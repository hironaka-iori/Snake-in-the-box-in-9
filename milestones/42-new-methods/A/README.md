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
