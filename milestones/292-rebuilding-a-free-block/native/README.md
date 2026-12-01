# Enumerating connectors and both ends

The input fixes the actual vertices in up to two inclusive index intervals of an induced seed path in $Q_8$ or $Q_9$. The target counts edges. A candidate may visit the fixed vertices in either direction, choose either endpoint freely and include any number of additional vertices.

## Why enumeration suffices

Inside a retained interval, every consecutive pair of vertices is a cube edge. Any induced path containing the pair must visit it consecutively. The whole interval is therefore a contiguous run, in one of its two orientations. Overlapping or adjacent seed intervals are merged. Distinct retained runs then have no edge between them, because the seed itself is induced.

With two runs, orient a candidate so that the first listed run occurs first. Choose its exit and the second run's entry. For a nonsingleton either end is possible. For a singleton there is one choice. Starting at the chosen exit, enumerate the connecting path. Each new vertex touches only its predecessor among the selected vertices. At the final insertion it must touch exactly its predecessor and the chosen entry. The fixed vertices of both runs participate in every adjacency check. This enumerates every connector of any possible length, including one using a single additional vertex.

The resulting connected run has two available ends. Grow one end, allowing it to stop at every prefix, then enumerate extensions at the other. Each insertion may touch only the current tip. Every partial construction is induced, and every feasible pair of tails has an enumeration branch. At a singleton the two initial tips coincide. With a single retained interval the search starts directly from its two ends. With no retained vertices, translation sends an endpoint to vertex zero, from which exhaustive one-ended growth suffices.

At each node, any additional vertex in a completion can touch at most two selected vertices, all of which must be still-available ends. It must be reachable from one of those ends through additional vertices satisfying this necessary condition. The search overestimates the reachable population of each cube parity. A path with $a$ available vertices of one parity and $b$ of the other has at most $\min\{a+b,2\min(a,b)+1\}$ vertices. The calculation includes the vertices already selected in these counts. A partial choice with insufficient capacity can be discarded.

An exclusion means that every branch completed or failed a necessary condition. Meeting the per-case node limit before exhausting those branches gives an open result. A positive result contains the ordered vertices, checked for distinctness, dimension, length, containment of the prescribed vertices and adjacency of every pair.

## Reproduction

[BlockSearch.cs](BlockSearch.cs) enumerates the paths. [search.py](search.py) compiles the worker using the project compiler and stores its source hash, the driver's hash, the seed hash and the full case digest in each result. The input is a JSON array or a JSONL file with one job per line. Each job supplies `id`, `dimension`, the ordered seed `path`, up to two inclusive zero-based `blocks`, `target` in edges and the positive node limit `cap`. The second argument is the output JSONL file. Use absolute paths for both arguments when invoking the project resource guard.
