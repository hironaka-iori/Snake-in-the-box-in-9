# Independent count of the longest native returns

Remove from the native eight-cube every site at Hamming distance at most one from either of the marked 35-edge and 12-edge fixed components. An independent graph construction, comparing all 256 site labels directly with those two ordered runs, yields two components. The following counts include both orientations of every nontrivial path and count each one-vertex path once in the column for all ordered paths.

| Native sites | Edges of the induced graph | All ordered paths | Maximum edges | Unoriented maximisers | Possible extremal start sites |
|---:|---:|---:|---:|---:|---:|
| 18 | 23 | 1,656 | 13 | 1 | 2 |
| 59 | 110 | 248,594,857 | 35 | 858 | 32 |

One of the 35-edge native paths in the 59-site component is

    0 8 9 11 27 26 18 82 114 122 123 121 125 117 119 103 102 110 108 104 96 97 65 69 77 79 95 94 92 84 20 21 23 7 6 14

The table concerns induced paths within these two components. It imposes no constraints on the opposite facet and asserts no particular realised length in the nine-cube. [Endpoint counts and witnesses on 59 sites](census-59.json) · [Endpoint counts and witnesses on 18 sites](census-18.json)

## Counting recurrence

At a current tip $v$, keep a set $A$ of vertices still allowed after all previously departed sites and their neighbours have been excluded. Discard all parts of $A$ unreachable from $v$ in the graph induced by $A\cup\{v\}$. Every nonempty continuation begins at exactly one vertex $u\in A\cap N(v)$. After that choice the remaining allowed set is $A\setminus N(v)$. This removes $u$ itself and all alternatives adjacent to the departed tip. Conversely every continuation in the resulting state extends the current path without introducing a chord. These disjoint cases, together with stopping at the current tip, give the recurrence.

For every state the program stores the largest further length, the number attaining it, and the total number of ordered continuations. The last number is one plus the sum of all child totals. The largest length is zero if there is no child, and otherwise one plus the largest child length. Its multiplicity is the sum over children attaining that maximum. For each possible starting site the initial allowed set is every other site. The sum of the extremal multiplicities, divided by two for the two directions, gives the count of unoriented longest paths. The table cache is bounded. Discarding a cached answer only requires evaluating the same recurrence again.

This computation made 54,674,887 recurrence visits for the 59-site graph. All 858 saved maximum supports in the primary census differ. A separate pairwise check verifies all 630 vertex pairs of each 36-vertex path and counts how often each site occurs as an endpoint. The resulting multiplicities agree with the independent counts at all 59 possible starting sites. The corresponding checks pass for the unique maximum on 18 sites. [Recurrence](continuations.cpp) · [Independent graph and witness checks](compartments.py) · [Rebuild and bank comparison](run.py) · [Resource receipt](recurrence-receipt.json)
