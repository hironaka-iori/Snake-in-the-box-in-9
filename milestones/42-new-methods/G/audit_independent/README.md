# Independent audit of W5 = 64 (G's "L <= 14" claim)

Written from scratch without using G's chainw.c.

W_k = max vertices of an induced path in Q9 = Q5 x Q4 using at most k-1 light-axis edges (k segments).

Two independent exhaustive searches:

- `vsnake.c`: plain vertex-level DFS, symmetry-broken (start 0, axes in first-use order).
  Run `./vsnake D C`, which searches Q_(5+D) with <= C light edges.
- `segsearch.c`: segment-level DFS. Run `./segsearch D K T [Wt...]`, with K = max light edges.
  It decides whether >= T vertices exist. With no Wt arguments the bound is the trivial 14 per segment.

| k | vsnake (max) | segsearch, trivial bound |
|---|---|---|
| 2 | 26 | T=27 NONE |
| 3 | 39 | T=40 NONE |
| 4 | 52 | T=53 NONE |
| 5 | 64 (34.7M nodes) | `segsearch 4 4 65`: NONE (4.48M nodes); `segsearch 4 4 64`: FOUND |

The coordinator re-ran both searches for k = 5 and got the same results. The 64-vertex witness was re-checked separately: it is induced, has 4 light edges and no chords.

Validation:

- Q5 = 14 and Q6 = 27 vertices, both exhaustive.
- A 51-vertex Q7 snake was found.
- vsnake_nosym agrees for W2..W4.

Reduction:

- A snake with L <= 14 crossings of some 4 axes has <= 15 segments.
- These group into <= 3 contiguous runs of <= 5 segments. Each run is an induced path with <= 4 light edges, so it has <= 64 vertices.
- Total vertices <= 192, so the snake has <= 191 edges.

Conclusion: no snake in Q9 with >= 192 edges crosses any 4 coordinate axes <= 14 times in total. The argument is computer-assisted (two independent programs).
