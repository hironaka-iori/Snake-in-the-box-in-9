# Arms and paths assembled from archived transition windows

## Joining two rooted arms

Translate the common endpoint to zero. For rooted induced paths $A$ and $B$, an axis permutation gives a valid join precisely when it sends every nonzero vertex of $B$ outside the union of $A$ and the neighbours of the nonzero vertices of $A$. Indeed, this condition excludes all repeated vertices and all cross-arm edges away from the centre. Both arms already satisfy the required adjacency conditions at the centre. Exchanging the arms replaces the permutation by its inverse, so identical input catalogues require only one order per pair. The [joining program](Join.cs) uses Hamming-weight and coordinate counts to rule out permutations, then checks all remaining choices against the actual occupied vertices.

The arm orientation matters. In $Q_4$ the path $(0,1,3,7,6,14)$ has one possible extension at 0 and two at 14. The [extraction step](arms.py) therefore takes both directions of every segment before identifying rooted paths by coordinate relabelling.

## Starting from an archived arm

With `--seed-edges 96`, the search starts from all 4,374 directed 96-edge segments of the 131 archived 191-edge snakes. The independent choice `--donors all` allows subsequent windows from all 1,173 archived 190- and 191-edge snakes. The program checks every window of the supplied seed and continues from its actual final $k-1$ transitions. It first tries the longest available recorded donor continuation for that seed. Other legal continuations are still available within the node limits.

The seed length can be varied. A separate `--seed-file` accepts one directed transition word per line, with an optional second word giving a preferred continuation beginning with that seed. Digits 0 to 8 identify the axes. A nonzero `--order-seed` deterministically varies both root and continuation order. With the full donor language, stored paths of 190 or 191 edges are checked against their respective archives. Each match receives an explicit coordinate permutation, translation and orientation. [Search driver](stitched.py)

## Consecutive transition windows

Fix a window length $k$. A candidate is an induced path in $Q_9$ such that each consecutive $k$-edge segment is isometric, in either direction, to a segment of a recorded 191-edge snake. Distinct windows may come from different donors. Only the overlap must agree in the candidate's actual cube coordinates.

The [search](stitched.py) writes each directed donor window with coordinates numbered in their order of first use. This is a complete invariant for a rooted directed segment under coordinate permutation and translation. The moving path begins at zero. Its first window is one of the directed representatives in the table.

The [enumerator](Stitched.cs) keeps the last $k-1$ transitions and a map from their local labels to actual coordinates. An observed next transition either repeats a label in the overlap or introduces a label absent from that overlap. In the second case every actual coordinate absent from the overlap is considered. A coordinate seen earlier in the whole path remains a separate possibility. Among coordinates never used anywhere on the path it suffices to consider the smallest available index, because a permutation fixing the entire existing path exchanges any two such coordinates.

A candidate vertex must be unoccupied and have the current endpoint as its only occupied neighbour. This condition inductively gives an induced path. Conversely, any qualifying induced path has a first window in the table and, after a single global renaming of its coordinates, follows one of the enumerated transitions at every step. This proves completeness whenever every initial window and all prescribed continuations have been exhausted.

The output distinguishes completed and partial initial windows. A global cap or per-window cap gives a bounded search. The counts at each length concern directed paths up to coordinate renaming and translation. Stored high-length representatives also identify path reversal. A stored 191-edge archive match carries a complete coordinate map, and the returned path and all its windows are checked again in Python. A witnessed 192-edge path stops the search.

## Results for the 131 recorded 191-edge donors

Every induced path whose consecutive 15-edge windows occur in the archive has at most 191 edges. The 191-edge equality cases are exactly the 131 recorded shapes, up to a cube isometry and path reversal. The full search visited 1,121,222,868 directed paths from 875 oriented starting windows. An independent predecessor-distance enumeration reproduced the length counts and all 131 maximisers. [15-edge enumeration](stitched-15-0-875-192-191-2000000000-0.json) · [Independent replay](independent-words-15-192.json)

| Window length in edges | Directed starting windows | Directed paths visited through 192 edges | Outcome |
| ---: | ---: | ---: | --- |
| 16 | 927 | 173,337,230 | Complete, 131 archived maximisers. [Receipt](stitched-16-0-927-192-191-1000000000-0.json) · [Independent replay](independent-words-16-192.json) |
| 18 | 1,029 | 69,596,697 | Complete, 131 archived maximisers. [Receipt](stitched-18-0-1029-192-191-1500000000-0.json) |
| 24 | 1,318 | 19,884,018 | Complete, 131 archived maximisers. [Receipt](stitched-24-0-1318-192-191-250000000-0.json) |
| 30 | 1,580 | 4,584,216 | Complete, 131 archived maximisers. [Receipt](stitched-30-0-1580-192-191-20000000-250000.json) |
| 60 | 2,868 | 808,950 | Complete, 131 archived maximisers. [Receipt](stitched-60-0-2868-192-191-20000000-250000.json) |

A longer snake containing only archived 15-edge windows would have a 192-edge prefix satisfying the same condition. The exhaustive exclusion at 192 therefore applies to every greater length. Equivalently, any 192-edge snake must contain a 15-edge window absent from all 131 donors in both orientations.

If all 14-edge windows of such a snake occur in the archive, both 14-edge subpaths of its missing 15-edge window occur there. Exactly 33 induced 15-edge shapes have this property, up to isometry and reversal. Any 192-edge snake must therefore contain either an unarchived 14-edge window or one of those 33 specified 15-edge shapes. [List of the 33 shapes](departures-15.json)

The initial 14-edge search completed 33 of 808 starting windows. It reached 27 archived 191-edge shapes in 750,000,000 visits. The remaining roots leave the 14-edge case open. [Bounded 14-edge search](stitched-14-0-808-192-191-750000000-0.json)
