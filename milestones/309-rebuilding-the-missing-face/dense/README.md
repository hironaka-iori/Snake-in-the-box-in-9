# Counting forests close to half occupancy

Exactly 76 component counts in the nine-cube now have a determined optimum. For example, the greatest number of edges in an induced linear forest is 192 for each component count from 55 through 64. For 65, 66, 67 and 68 components the respective optima are 190, 188, 186 and 184. The component count of a single snake is one. [All 76 values and explicit extremisers](q9-complete.json)

Let the deficiency of a forest on $v$ vertices in $Q_9$ be $256-v$. Every forest of deficiency at most nine has a unique saturated forest containing all except at most two of its vertices. The computation classifies every such forest by its deficiency, its number of components and its number of vertices outside its saturated forest. [Sharp template theorem](../theory/outliers.md)

| Vertices | All labelled forests | With exactly one outside | With exactly two outside |
|---:|---:|---:|---:|
| 256 | 30,548 | 0 | 0 |
| 255 | 7,820,288 | 0 | 0 |
| 254 | 997,086,720 | 0 | 0 |
| 253 | 84,420,008,960 | 0 | 0 |
| 252 | 5,339,565,566,720 | 0 | 0 |
| 251 | 269,114,215,007,232 | 110,444,544 | 0 |
| 250 | 11,257,967,799,077,376 | 27,758,204,928 | 0 |
| 249 | 402,072,760,574,201,856 | 3,473,400,185,856 | 0 |
| 248 | 12,514,695,084,993,078,656 | 288,515,584,157,696 | 6,117,672,960 |
| 247 | 344,859,323,932,723,919,872 | 17,897,114,107,830,272 | 1,519,035,033,600 |

For each of the six saturated shapes and each choice of zero, one or two outside vertices, enumerate deletions on each path of the saturated forest. Each path has at most seven vertices. Group choices that give the same number of deletions, surviving path components, and contacts with each outside vertex. A surviving component may meet either outside vertex at most once. With two outside vertices, at most one surviving component may join them, and none may join them if they are already adjacent. These conditions exclude every cycle after the old path components are contracted. A separate degree check at the contact vertices and the outsiders excludes branching. Multiplying the per-path totals and the number of labelled placements gives the displayed counts. [Zero or one outside vertex](census.py) · [Two outside vertices](pairs.py)

At any fixed component count, each additional vertex contributes one edge. The first occurrence of that component count as deficiency increases therefore attains its global edge maximum. The reconstruction records a saturated mask, the deleted vertices and the inserted vertices for each of the 76 cases. An independent calculation recovers the actual cube graph of every supplied extremiser and checks all row totals against the closed count for zero outside vertices. [Independent audit](../grow/dense-audit.json) · [Eight-dimensional census](q8.json)
