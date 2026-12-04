# Joining two arms at one vertex

**A nine-dimensional snake with a terminal copy of Carlson's 98-edge eight-dimensional path has at most 188 edges. With any of the five 96-edge arms from the published one-crossing 191s as a terminal path, the maximum is exactly 191.** These statements allow every extension in the nine-cube. A second result determines the minimum dimension needed to place Carlson's entire 98-edge path and each of the eleven stored 96-edge paths together at one endpoint. Their combined 194 edges require dimension 13 or 14 in every case. The nine-dimensional optimum remains open. [Donor paths](../248-rooted-arm-capacity/parents.json) · [Placement certificates](pivot.json)

## A restriction at every pivot of a long nine-dimensional snake

**At every cut of a snake of 185 or more edges in the nine-cube, at least one of the two arms uses all nine directions.** Translate the pivot to zero. If the first arm omits direction $i$ and the other omits a different direction $j$, neither arm can visit a vertex with both bits equal to one. If they omit the same direction, the whole path lies in one facet. Both conclusions contradict the four-pattern theorem for every pair of coordinates from 185 edges onwards. Its bound is obtained by counting at most 64 sites in the one occupied seven-dimensional fibre on one side and at most 121 in the opposite facet. [Pair-projection proof](../313-three-coordinate-intervals/fibres/projections.md) · [Facet bound](../311-changing-a-parity-class/theory/arbitrary122.md)

Equivalently, if $f_i$ and $g_i$ are the first and last step indices of direction $i$, then $\max_i f_i\leq\min_i g_i$. Otherwise cutting after the earliest last use leaves one missing direction on each side. Thus the nine usage intervals have a common step index. In particular, two arms copied intact from lower-dimensional cubes cannot join at a vertex to produce 192 in the nine-cube. A crossing edge between disjoint arms is a different construction. [Opposite-facet joins](../248-rooted-arm-capacity/README.md)

## The minimum dimension of an arbitrary fixed pair

Root two nonempty ordered induced paths $A,B$ at zero in their smallest native cubes of dimensions $a,b$. A relative placement identifies some used directions of one arm with distinct used directions of the other. It is specified up to a common cube symmetry by a partial matching $M$ of the two direction sets. A matching of size $s$ uses $a+b-s$ ambient directions. For any nonroot vertices with supports $X,Y$, their cross-distance is

$$
|X|+|Y|-2\,|M\cap(X\times Y)|.
$$

The joined path is induced precisely when every such distance is at least two. Each arm already has the required distances to the pivot. Removing identifications only increases cross-distances. Hence **the minimum ambient dimension of a join is $a+b-\nu$, where $\nu$ is the largest feasible matching size**. To decide existence in $Q_n$, with $a,b\leq n$, it suffices to test rank $\max(0,a+b-n)$. A conflict at rank $s$ can involve only vertices of root-distance at most $s+1$. Indeed their weights must agree or differ by one and the smaller support must be matched entirely into the larger.

For a rooted arm $A$, let $H_A$ consist of the vertices of its native cube whose distance from every nonroot arm site is at least two. A rank-$s$ matching identifies coordinate faces $F_A,F_B$ of dimension $s$ through the two roots. The precise criterion is that every nonroot arm site in $F_A$ maps into $H_B$, and every nonroot arm site in $F_B$ maps into $H_A$. If both sites have a one on private coordinates, their distance is at least two since the private coordinate sets are disjoint. If either lies in the shared face, its distance to the entire opposite arm can be measured in the opposite native cube. This proves both directions. Counts by root-distance inside the face can reject a matching before a coordinate bijection is chosen.

When $H_B$ is empty, $F_A$ must intersect $A$ only at the root. Write $e(A)$ for the largest dimension of a rooted coordinate face with that property. If both hole sets are empty, then $\nu=\min(e(A),e(B))$. The upper bound follows from the face criterion. For attainment, identify any two root-only faces of that dimension. The same equality holds when only $H_B$ is empty and $e(B)\geq e(A)$.

## Carlson's 98 compared with eleven 96s

Each entry gives the minimum dimension for the stated ordered arms. The bits in the headings select the first (0) or last (1) listed endpoint, first for Carlson, then for the 96-edge donor. [All 44 explicit 194-edge paths and exclusions one dimension lower](pivot.json) · [Reproduction](pivot.py)

| 96-edge donor | 00 | 01 | 10 | 11 |
|---|---:|---:|---:|---:|
| 15 | 13 | 13 | 14 | 13 |
| 16 | 13 | 13 | 13 | 13 |
| 17 | 13 | 14 | 13 | 14 |
| 30, 49, 59, 69, 73 | 14 | 14 | 14 | 14 |
| 99, 114, 901 | 14 | 13 | 14 | 13 |

There are 15 minima of 13 and 29 of 14. The calculation chooses the shared axes independently in the two eight-cubes. Group each nonroot site by the weight on its private axes. Let $A_0,A_1$ be the sets of shared-coordinate projections at private weights zero and one, and similarly for $B$. With $N[A_0]$ the closed neighbourhood in the shared cube, the two exact checks for a shared bijection $\pi$ from $B$ to $A$ are

$$
\pi(B_0)\cap(N[A_0]\cup A_1)=\varnothing,
\qquad \pi(B_1)\cap A_0=\varnothing .
$$

Private weights at least two already give sufficient distance. We compare the two demands and capacities by shared Hamming weight in both directions, then try every remaining bijection. For each minimum, the recorded construction was checked on all pairs of vertices of the joined path.

Donor 73 illustrates the lower bound without a permutation search. From either root its nonroot sites dominate all 256 vertices. At either Carlson root, each of the 56 coordinate three-faces contains another Carlson site, and a two-face containing only the root exists. The record lists the empty two-faces. Both roots of donor 73 also have empty two-faces. Exactly two axes can therefore be shared. For the two first endpoints, place Carlson on axes $0,\ldots,7$ and map donor 73's axes in order to $(1,2,8,9,10,11,12,13)$. Traversing Carlson backwards to zero and then donor 73 forwards gives the explicit 194-edge snake in $Q_{14}$.

## Extending an eight-dimensional terminal arm in the nine-cube

Place the eight-dimensional arm $B$ in a facet. Each additional site of a partner in that facet must lie in $H_B$. For Carlson, in its original coordinates, the sites at distance at least two from all 99 arm vertices are $61,144,240$. Removing either endpoint when computing the closed neighbourhood gives exactly the same three holes in the original frame. They are pairwise nonadjacent and none neighbours either endpoint. Thus a nonempty extension must leave the facet on its first step. Any later return can only be its last step, because the opposite-facet copy of the return site is its sole possible neighbour on the extension. This also applies independently on both sides of an internal copy. Round 282 established the same isolated-return argument for 22 other retained middles. [Hole lists at both roots](pivot.json) · [Earlier argument](../282-eight-dimensional-middle-in-the-full-cube/METHOD.md)

Round 249 bounds the opposite-facet partner by 88 edges at each Carlson endpoint. Removing a possible final return leaves a single-crossing path with at most $98+1+88=187$ edges. Hence **every nine-dimensional snake with a terminal Carlson copy has at most 188 edges**. Round 276 attains 180 at either endpoint. Attainment of 188 requires an 88-edge partner terminating at one of the even holes, $144$ or $240$ in the original coordinates. Both Carlson endpoints are even, so parity permits these sites. The audit input hash and the two Round 276 parent shapes were matched to this donor. [88-edge ceiling](../249-long-parent-joins/audit98.json) · [180-edge witnesses and remaining length-88 prefixes](../276-partners-of-optimal-arms/README.md)

In contrast, for each of donors 30, 49, 59, 69 and 73, $H_B$ is empty at either endpoint. Every nonempty terminal extension crosses immediately and can never return. Round 248's exhaustive opposite-facet bound and its 191-edge constructions thus give **exact maximum 191 without any crossing hypothesis** for a snake having any one of these five as a terminal arm, with the choice of endpoint free. [Nonroot domination checks](pivot.json) · [Single-crossing maxima and witnesses](../248-rooted-arm-capacity/README.md)

## An internal Carlson copy at length 192

Both arms outside such a copy must be nonempty by the terminal bound. The original facet contains Carlson and a subset $U\subseteq\{61,144,240\}$ of size at most two. Its extra vertices are terminal returns, at most one on each arm. There are seven candidate subsets. The opposite facet must contain exactly $94-|U|$ sites inducing two disjoint paths with no edges between them, allowing a one-vertex path. One path starts at the copy of Carlson's first endpoint and the other at the copy of its last endpoint. They avoid the projections of every other Carlson site. Each member of $U$ must be the far endpoint of a different path in the opposite facet. Crossing back there then finishes that arm. These conditions suffice because across facets only equal projections are adjacent. All endpoint assignments must be allowed. This reduction leaves a finite opposite-facet problem. No 192-edge path follows from the reduction alone.

None of the 22 excluded Round 282 intervals and no copy of the central 91-edge Round 284 interval occurs in Carlson's path. The check normalises every possible window in both traversal directions by first occurrence of axes. Round 321 subsequently excluded all six parity-feasible 192-edge cases arising from the seven subsets. [Round 282](../282-eight-dimensional-middle-in-the-full-cube/README.md) · [Round 284](../284-unrestricted-93-edge-middle/README.md) · [Window comparison](pivot.json) · [Subsequent six exclusions](../321-rejoining-a-severed-arm/carlson-192.json)

For independent-arm searches, the new filters concern native dimensions, private directions and visits to the common face. Round 305 already used radial and coordinate counts for fixed nine-dimensional placements, and Round 306 exhausted joins of pairs of pieces from the 1,173 archived long donors. A new direct midpoint attempt must therefore supply a 96-edge arm absent from those donors and at least one arm that uses all nine axes. [Fixed-dimension placement search](../305-rebuilding-the-middle/bridges/README.md) · [Coverage for all archived cuts](../306-joining-interior-segments/README.md)
