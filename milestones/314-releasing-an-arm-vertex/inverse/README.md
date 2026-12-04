# Inverting a reconstruction with a released exterior vertex

A 90-edge donor in the eight-cube reconstructs Carlson's 98-edge snake when one vertex of an exterior arm is released and the three resulting gaps are joined. No ordinary translation of an interval of that donor, with any two connecting paths, can reconstruct the same target up to any cube isometry or reversal. There are corresponding examples giving 181 to 191 and 184 to 190 in the nine-cube. These results distinguish the constructions even when the two connections can have arbitrary lengths.

## Constructing the shorter donors

Start with a verified two-connection reconstruction of a target snake. Denote its original donor by $D$, its translated interval by $I$, and the target vertices in that interval by $T$. Replace a contiguous piece of one exterior arm from $D_a$ to $D_b$, where $b-a\ge2$, by the two edges through a vertex $x$. Both $D_a$ and $D_b$ must be neighbours of $x$. The shortcut gives an induced donor precisely when every retained vertex adjacent to $x$ is one of these two neighbours and $x$ itself is absent from the retained vertices. Indeed the surviving edges and distances among old vertices are inherited from $D$, and the order change gives no new consecutive pair of old vertices.

Require $x$ to lie in the closed neighbourhood of $T$. Keeping this occurrence of $x$ while translating the interval then gives a repeated vertex or an extra adjacency to $T$, since the arm and translated interval are separated by a connector of length at least two. Releasing $x$ permits reconstruction of the original target by reinstating the old arm piece together with the two original connectors. This includes the case $b-a=2$, which changes one corner with no increase in the length of that gap. The other two connections still lengthen the overall path. Cube parity forces $b-a$ to be even.

Enumerate $x$ in the closed neighbourhood of $T$, and consider all pairs of its neighbours on the same exterior arm. Keep each admissible ordered interval satisfying the preceding criterion. The construction is complete for this inversion of each chosen initial decomposition. The initial lists use one saved decomposition per inequivalent previous donor, so other decompositions of the same target can give further donors. [Enumeration](controls.py) · [Earlier decompositions](../../313-three-coordinate-intervals/ports/README.md)

| Target bank | Initial decompositions | Successful placements | Placements obstructing a translated endpoint | Placements with a third connector longer than two edges | Inequivalent donors obtained |
|---|---:|---:|---:|---:|---:|
| Carlson's 98-edge snake | 2 | 7 | 3 | 5 | 7 |
| Nine-cube 191-edge records | 743 | 5,703 | 3,722 | 5,576 | 5,287 |
| Nine-cube 190-edge archive | 3,958 | 33,107 | 21,361 | 32,168 | 26,764 |

The even donors include two of length 184, 129 of length 182 and 71 of length 180. The compressed lists give the donor, target index, translation, released site and ordered intervals of the target. Every distinct donor passed a direct induced-adjacency check. [Eight-cube donors](eight98-0-2-donors.json.gz) · [Odd nine-cube donors](records-0-743-donors.json.gz) · [Even nine-cube donors](near190-0-3958-donors.json.gz)

## Excluding every ordinary two-connection reconstruction of a given pair

**Transition-word criterion.** An induced donor $D$ produces an induced target $Q$ by one interval translation of weight at least two and two arbitrary connectors if and only if the following deletion is possible in the transition word of $Q$. Delete two disjoint contiguous words, separated by at least two surviving transitions, with equal nonzero displacement of weight at least two. The remaining word must coincide with the transition word of $D$, up to a common coordinate permutation and optional reversal.

Each deleted word records a connector. Both have the same displacement because their endpoints differ by the translation of the middle. Traversing the remaining word therefore recovers the donor, with the middle translated back. Conversely, anchor the recovered word at the first vertex of $Q$ and apply that translation to its middle. Reinserting the two deleted words recovers $Q$ in its given order. The equality up to permutation and reversal includes every placement of $D$, because matching the initial vertex supplies the remaining cube translation. The interval has at least two edges since a one-edge middle would leave adjacent original joining vertices as a chord. A translation of weight one also cannot explain the strict gains below: each pair of connector endpoints is adjacent and an induced path between them must use their common edge. [Complete recognition and witness reconstruction](word.py)

| Cube | Donor edges | Target edges | Connector lengths in target (two ports, then released gap) | Two-connector deletions with the required total gain and equal displacement | Matching donors |
|---|---:|---:|---|---:|---:|
| $Q_8$ | 90 | 98 | 6, 2, 2 | 398 | 0 |
| $Q_8$ | 80 | 98 | 6, 2, 12 | 248 | 0 |
| $Q_9$ | 181 | 191 | 5, 5, 2 | 2,713 | 0 |
| $Q_9$ | 177 | 191 | 5, 5, 6 | 2,953 | 0 |
| $Q_9$ | 184 | 190 | 4, 2, 2 | 1,798 | 0 |
| $Q_9$ | 180 | 190 | 4, 2, 6 | 2,310 | 0 |

For the 177-to-191 reconstruction, the three endpoint distances are 3, 3 and 2. All three connections in this example are strictly longer than the respective distances. All target lengths in the table were already available as explicit snakes. [Eight-cube comparisons](verified-eight98-0-2.json) · [191-edge comparisons](verified-records-0-743.json) · [190-edge comparisons](verified-near190-0-3958.json)
