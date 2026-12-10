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

## Results
See the "Status" section, which is updated at the end of the session.
