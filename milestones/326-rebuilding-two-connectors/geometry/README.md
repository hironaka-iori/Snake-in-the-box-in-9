# Two returns in the six-cube and the two adjacent 88-edge windows

## Exact lower-dimensional comparison

Fix a coordinate facet of the six-cube. In a snake, designate a horizontal run in this facet as the main run. Require two other runs in the same facet, each entered and left by a vertical edge. Their lengths can be arbitrary. Every such returned run has at least two edges. A singleton has at most one vertical edge, and two adjacent horizontal vertices with both vertical edges would form a square.

**The longest possible main run has six edges. With six main edges and two returned runs of exactly two edges each, the maximum total length is 25. Allowing one of these returns a third edge raises the maximum to 26.** The outer ends and all other sites are free. The following maxima use the lengths of the two opposite-facet connectors between successive marked runs. A geodesic connector has length equal to the Hamming distance of its ends.

| Restriction on a snake with six main edges | Two returns of two edges | Arbitrary return lengths |
| --- | ---: | ---: |
| Both connectors geodesic | 25 | 26 |
| Exactly one geodesic | 24 | 25 |
| Neither geodesic | 23 | 23 |
| Main run between the returns | 24 | 25 |
| Main run outside the two returns | 25 | 26 |

Thus every 26-edge example under the six-edge condition has the main run outside the two returns, one return of two edges and the other of three, and two geodesic connectors. One such path, with the native facet numbered 0 through 31, is

```text
0 1 3 7 15 13 12 44 36 37 53 21 20 22 30 62 63 59 27 25 24 56 48 50 34 42 10
```

**Native enumeration.** Translate the first vertex of the ordered main run to zero and label axes by the order of their first appearance. Extend by each previously used axis or the first unused axis, whenever the new vertex is distinct and adjacent only to the last vertex. This enumerates representatives of every oriented main run. Every returned run supplies three consecutive vertices outside the closed neighbourhood of the main run. The two triples must be disjoint with no edge between them. The counts of unordered pairs of triples for main lengths zero through six are 4,395, 1,632, 624, 189, 129, 52 and 29. No longer main run admits any such pair. Five normalised main runs occur among the 29 arrangements. The counts use labelled remaining axes and may include configurations equivalent by reversal or permutation of unused axes.

**Two complete computations.** For each of the 29 arrangements the first computation requires all three native runs and their four opposite return tips. Only additional native vertices outside their closed neighbourhood are allowed, since the designated runs here have their exact lengths. It enumerates every ordered induced path in the remaining graph, accepting when it contains all forced sites. After taking a step, the earlier endpoint's other neighbours become forbidden. If two unvisited forced neighbours meet that endpoint, no completion is possible. Each accepted path is counted in one orientation. Every displayed maximum has a saved sequence checked against all pairs. [Enumeration](six_cube.py) · [Distributions and witnesses](six-cube.json)

The second computation starts from each of the five six-edge main runs, extends one end and then the other through the whole six-cube, taking a vertical first step at each end that grows. There are 660,117 pairs of extensions, including empty extensions. Their resulting horizontal runs give all returns of arbitrary length. The calculation inspects lengths from 19 onwards. Shorter snakes cannot contain the three marked runs, since the main run, two returns, two connectors and necessary crossings require at least $6+4+4+5=19$ edges. The two-short-return distributions agree at every length for every main run in the independent traversals. Across the five normalised placements, ten such paths have length 25. Two paths have length 26 with a three-edge return. No other pair of return lengths occurs with six main edges. [Whole-cube traversal](replay_six.py) · [Counts and witnesses](six-cube-replay.json)

## Releasing one endpoint of the marked 89-edge arm

In donor 59 the first 89 edges run from 0 to 11. Dropping vertex 11 leaves the first 88 edges, ending at 27. Dropping vertex 0 leaves edges 2 through 89, running from 8 to 11. The following counts cover all native occupations and crossing choices compatible with these retained intervals and at least two other nonterminal native runs. They allow the main run to extend, both ends to move, longer returns, and additional native sites.

| Retained donor vertices (zero-based indices) | Native sets | Sets restoring the original arm | Sets with exactly 88 main edges | Crossing choices in all sets | Realised choices |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 through 88 | 39 | 6 | 33 | 117 | 117 |
| 1 through 89 | 12 | 6 | 6 | 36 | 36 |

For an exact main run of 88 edges, the following decomposition counts the sets before choosing which of its tips cross.

| Window | Two and two, without / with singleton | Two and three, without / with singleton | Three and three |
| --- | ---: | ---: | ---: |
| 0 through 88 | 12 / 4 | 12 / 2 | 3 |
| 1 through 89 | 2 / 2 | 1 / 1 | 0 |

To exhaust the native choices, grow the prescribed arm in both directions without chords. Extra sites must lie outside the closed neighbourhood of the resulting run. Enumerate all subsets there and retain induced linear forests. Every component must cross. A singleton requires its sole vertical edge and is a global endpoint. A nonsingleton component crosses at one or both tips. Two adjacent tips cannot both cross. Require at most two native global endpoints and at least two off-main components with both tips crossed. The only additional native component in any resulting set is an optional singleton. The archived chart lists its location, the complete runs and each possible crossing set.

For each chart, order and orient the native runs, then construct the opposite-facet connectors one at a time while excluding conflicting vertices and their neighbours. At an exterior crossed tip of a nonsingleton component, include its opposite mirror as a terminal vertex. Each positive chart has an explicit full sequence. All sequences were checked for distinctness, every pairwise adjacency, the native set and the exact crossing set. Six masks in each window restore precisely the original 89-edge arm, and their crossing charts agree up to isometry with the original charts. [Enumeration and construction](shortened.py) · [All choices and ordered paths](shortened.json)

### Transfer across the released tip

Let $e$ be the newly exposed end and $t$ its removed neighbour. Suppose the only neighbour of $t$ in the shortened native occupation is $e$. Write $e'$ and $t'$ for their opposite mirrors. In a snake of at least 191 edges with either shortened window and both returns, **exactly one of $e',t'$ must be occupied**. If both are absent then $e$ is a global endpoint, and appending $t$ gives an excluded snake containing the original 89-edge arm. This first case is already impossible at length 190. If both mirrors are present, the induced path must contain $e,e',t'$ consecutively, up to reversal. Replace $e'$ by $t$. Its native neighbour $e$ and its mirror $t'$ give precisely its consecutive adjacencies. This preserves length and the two returns and restores the excluded arm. The argument uses the Round 326 exclusion at every length of at least 191.

All six exact-88 sets in the second window satisfy the sole-neighbour hypothesis. Six of the 33 exact-88 sets in the first window satisfy it as well. Each of the other 27 contains native site 43, which is adjacent to the released tip 11. The unrestricted mirror transfer just proved does not apply to those 27.

The first window admits three placements with both native returns of three edges. Their pairs are $(36,52,60,56)$ with $(42,43,47,45)$, $(36,52,60,62)$ with $(42,43,47,45)$, and $(36,52,60,56)$ with $(42,43,47,63)$. Each uses site 43. Seeds of 103, 107 and 108 edges realise the three crossing choices for each pair. These are concrete starts for fresh opposite-facet constructions. Their attainable maximum in nine dimensions remains undetermined by this census.
