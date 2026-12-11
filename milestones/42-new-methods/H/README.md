# H: exact "fibre-chain" search in the Q6 x Q3 product family

Worker H (Dec 2026). Status: in progress. See "Results" for what is decided so far.

## Model
Coordinates (u, f): u in Q_D (heavy), f in Q_L (light). A snake with light word w (k moves) is
k+1 segments; segment i is an induced path of Q_D inside fibre g_i (g_0 = 0, g_{i+1} = g_i ^ (1<<w_i)),
and the last point of segment i is the first point of segment i+1 (the light move happens there).
The snake conditions in Q_{D+L} are exactly:
- (a) segments in the same fibre: disjoint and non-adjacent in Q_D;
- (b) segments in Q_L-adjacent fibres: disjoint, except the junction point of walk-consecutive segments
  (the junction is the end of one and the start of the other);
- (c) each segment is an induced path.
Vertices = sum |P_i|, edges = vertices - 1. A 192-edge snake needs sum |P_i| = 193.

## Engine (`fchain.c`)
Bitmask DFS over segments (uint64 masks over Q6).
- Symmetry: Aut(Q_D) acts on all fibres at once, so the first segment of maximal length (position S)
  is taken from the canonical list (start 0, coordinates introduced in order). Segments before S are
  strictly shorter, after S at most as long. S runs over all positions. Light words are taken up to
  Aut(Q_L) and reversal (`words.py`).
- Order: contiguous along the walk from S (the longer side first).
- Bounds: for every unplaced segment, its region (allowed points, forced endpoints from placed
  neighbours); upper bound = min(cap, |region|), made exact by a threshold DFS (`maxpath`) when the
  region has <= 44 points or the segment is closed. Path DFS prunes with flood-fill reachability and a
  bipartite-colour bound. Fibre caps: a fibre holding c segments has at most F(c) vertices
  (`forest6.c`: Q6 F = 27, 28, 28, 28, 29 for c = 1..5; Q5 14, 14, 15, 16, 16, 16; Q4 8 for c <= 6).
- Leaf: when every unplaced segment is closed (all its interacting segments placed), the remaining
  segments are independent and their exact maxima are summed.

## Soundness checks
- Brute force (`brute.c`): all snakes of Q5 from vertex 0, max vertex count per light word.
  `selftest.py` runs fchain at V = max (must find, solution checked with src/check.py) and V = max+1
  (must not). Q2 x Q3: 1267 words, Q3 x Q2: 85 words, 0 mismatches, with and without fibre caps.
- `forest6.c` checked against a subset brute force on Q4 (max induced linear forest = 8 for c = 1..4).
- Q7 = Q4 x Q3: words up to 10 letters at V = 51: a 50-edge snake (= a(7)) is found with word
  0012100102 and passes check.py (logs/calib_q7_V51.txt; 7 words with long 0-runs timed out at 60 s).
- Bank 127 (word 010200001012, Q6 x Q3): with its first 5, 7 or 9 segments fixed (`FIXFILE`), the
  engine re-finds a valid 191 (check.py OK); with 5 fixed in 18 s.
