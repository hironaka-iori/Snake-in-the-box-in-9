# Round 286. Every lift of an archived projection interval

**The exact maximum is 191 when the entire ordered projection of a nine-dimensional snake is a consecutive interval of a projection of any archived 190- or 191-edge donor.** Any of the nine projection coordinates is allowed. Every crossing of that coordinate may be inserted, removed or relocated. Reversal and cube isometries preserve the result.

To project a snake, delete one coordinate and merge consecutive copies of the same vertex. The resulting eight-dimensional path may have chords. Every crossing in a lift visits both copies of one projected vertex. The [lifting criterion and proof](METHOD.md) determine exactly where this is possible.

| Input | Donors | Projected intervals, counting axis and position | Exact maximum over all intervals and axes of each donor |
|---|---:|---:|---|
| Nine-cube, 190 edges | 1,042 | 137,136,603 | 776 donors reach 190, 266 reach 191 |
| Nine-cube, 191 edges | 131 | 17,423,378 | All 131 reach 191 |
| Eight-cube, 96 edges | 11 | 323,889 | Seven donors reach 96, four reach 97 |
| Eight-cube, 98 edges | 1 | 30,667 | 98 |

For example, donor 190-537 keeps its entire 153-edge projection along coordinate zero. Replacing 37 crossings by 38 gives a checked 191-edge snake. The transition digits specify which zero-based coordinate to flip at each step. [Explicit 191-edge and 97-edge examples](examples.json)

The two nine-dimensional banks account for 154,559,981 intervals. This counts occurrences; the same projected path may occur several times. Each maximum includes the original donor as an admissible lift. Every recorded improvement has an explicit ordered path and a pairwise check for distinctness, consecutive edges and nonconsecutive chords. The 282 recorded improving donor–axis pairs at length 191 gave 108 shapes, all represented in the 191-edge archive. These are the witnesses returned by the optimiser; other maximising lifts were not enumerated. [Counts](summary.json) · [Per-axis maxima and explicit constructions](projection-results.json) · [Comparison with the archive](attaining-shapes.json)

A separate calculation reversed each donor and solved linear equations for crossings between chord endpoints. It verified each of the 10,557 nine-dimensional donor–axis maxima and the 96 eight-dimensional control maxima. Across both dimensions 54,348 intervals required solving parity equations after elementary upper bounds. At most four variables remained free after elimination. This is a written lifting theorem with two native finite calculations. [Optimisation](Lift.cs) · [Independent calculation](replay.py) · [Independent results](independent-replay.json) · [Run receipts](runs/)

A 192-edge snake must have a new projected order in every coordinate, relative to the two archives and their contiguous intervals. A construction can still reuse a proper projected piece and continue beyond it. The global reviewed bounds remain 191 and 230. [Contributor theorem and audit](contributor.json) · [Published 191-edge construction](https://arxiv.org/abs/2607.15270)
