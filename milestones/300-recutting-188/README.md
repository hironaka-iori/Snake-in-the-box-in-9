# Reconstructing a snake or a coil from 188 edges

**A 192-edge snake must have a 15-edge segment absent from all 131 archived 191-edge snakes**, even after coordinate permutations, translations and reversal. More precisely, among all snakes whose 15-edge segments each occur somewhere in the archive, the maximum is 191 and the equality cases are exactly those 131 shapes. Different segments may come from different donors. The complete enumeration from 875 directed patterns visits 1,121,222,868 directed paths up to coordinate relabelling and translation. It recovers 262 directed paths of length 191 and reaches none of length 192. [Local reconstruction and proof](arms/README.md) · [Predecessor-distance enumeration](arms/independent-words-15-192.json)

To search for a longer snake, first consider the case in which all its 14-edge segments are archived. At least one missing 15-edge segment must occur, and its two 14-edge truncations both occur. There are exactly 33 possible shapes for that segment. Enumerate every archived directed 14-edge pattern, append each previously used axis or one previously unused axis, and require that the last 14 edges occur. Remove the recorded 15-edge patterns, chorded paths and isometric duplicates. Of the remaining 33, nine have endpoints at Hamming distance three, nineteen at distance five and five at distance seven. [All 33 shapes with donor positions for both truncations](arms/departures-15.json)

Let the closed catalogue be the 22,526 occupied eight-dimensional facet shapes obtained in [Round 299](../299-generated-facets/README.md). A coordinate split of a snake has two occupied halves. Call an 188-edge segment recognised if both halves of at least one split occur in this catalogue, up to cube isometries. All unknown paths and cycles in the statements below are allowed to use the whole nine-cube.

**A 192-edge snake can contain no recognised 188-edge segment. A coil of at least 192 edges contains a recognised 188-edge segment if and only if it is the published 192-edge coil, up to cube isometry.** For an unknown 192-edge snake, this gives five consecutive windows and nine coordinate directions per window. In each of those 45 cases at least one occupied half must lie outside the closed catalogue.

## The 188-edge census

Trying every pair of catalogue facets in every compatible relative placement gives 6,554,555,173 isometries aligning the prescribed crossing sets at the 188-edge threshold. Of these, 70,976 have exactly the prescribed contacts and 51,215 give a connected path. Subtracting the 38,568 placements already accounted for at 189 or above leaves 12,647 placements at exactly 188, in **6,558 distinct shapes**. This is the entire set of recognised segments. Every shape has a saved ordered path and a pair of source facet maps. Splitting each in all nine directions adds **30,068 distinct facet shapes** to the original 22,526. The enumeration includes windows of the archived paths. [First census](level-1-summary.json) · [Paths, placements and new facets](level-1.json.gz)

The closed family itself has 5,268 distinct windows of length 188. Exactly 3,591 occur in the 6,558-shape census. Of the 30,068 new facet types, 13,269 occur only on these windows, 14,973 only on the other 2,967 parents, and 1,826 on both. Omitting existing windows from the search would therefore lose 13,269 new types. [Provenance census](origins.json)

## When both ends can grow

For an even-length path with distinct tips, let $a$ and $c$ be individually legal additions to the two ends. They can coexist because they have the same parity and each sees just its own tip. Let $W$ consist of all unoccupied vertices having no neighbour in the original path. Write $B_a=N(a)\cap W$ and $B_c=N(c)\cap W$. A second vertex at the left end may be any site of $B_a\setminus B_c$, and a second at the right any site of $B_c\setminus B_a$. The choices lie in disjoint sets and have the same parity. Thus the number of extensions by two edges at each end, for the marked central path, is

$$
\sum_{a,c}|B_a\setminus B_c|\,|B_c\setminus B_a|.
$$

For the same choices, each site of $B_a\cap B_c$ closes the path through $a$ and $c$ into an induced cycle with four more edges than the original path. Conversely, every such cycle containing the marked arc supplies precisely those three outside sites. The two counts distinguish an available pair of separate tails from an available closure into a coil.

| Greatest length of a snake containing the entire recognised 188-edge segment | Number of segment shapes |
|---|---:|
| 188 | 2,956 |
| 189 | 2,423 |
| 190 | 844 |
| 191 | 335 |

These are exact maxima, obtained by trying every way of adding up to four vertices, in any division between the ends. Any longer path could be shortened to 192 at the ends while keeping the marked segment. Only 129 of the 131 archived 191-edge snakes occur among the extensions. The two exceptions are bank indices 127 and 128, numbered from zero. For both of them all four 188-edge windows fail recognition in every axis, even though every whole-path split uses closed-catalogue facets. At 190 edges the extension census reaches 707 shapes, all archived. [Endpoint census](tips/joins.json) · [Geometry of both exceptions and of the coil](tips/geometry.json)

Of the 6,558 recognised 188-edge shapes, 5,954 have no legal first addition at both ends and 508 more have no pair of individually legal two-step tails. The remaining 96 give 114 prospective pairs. All conflict when used together. In 96 pairs both second vertices coincide. The remaining 18 produce a single unwanted adjacency. Every resulting coil is isometric to the published 192-edge coil, and its 192 arc positions yield exactly these 96 shapes. A longer coil would have at least 194 edges by bipartiteness. A consecutive 192-edge extension of a marked 188-edge arc would then be an induced path, which the table excludes. This proves the coil recognition assertion. In eight dimensions the central 94-edge segment of Carlson's 98-edge example has one compatible pair and recovers the longest snake. [Eight-dimensional construction](tips/control.json) · [Published record and data](https://arxiv.org/abs/2607.15270v3)

## Direct facet returns

Allow each of the 30,068 additions to join any facet in the expanded 52,594-shape catalogue, including another addition. At threshold 192, all 1,856,209 maps matching the crossings create an extra contact. At threshold 190, 289 of the 116,186,380 matching maps give exactly the required contacts, but none gives a connected path. This covers one return after the 188-edge joins. [192-edge search](probe-2-192-summary.json) · [190-edge search](probe-2-190-summary.json)

At threshold 189, 179 connected placements involving an added facet give exactly 156 distinct paths. These contribute a further 1,023 facet shapes. Separately, opening a cycle and reconnecting it to the path in the 275 two-component placements from the 190 threshold produced 8 paths of length 189 and 118 of length 188 outside the preceding pool. The run considered ten specified pairs of path trimming and cycle opening sizes and connectors with at most ten new vertices. Fourteen three-component placements are outside that reconstruction. [First complete return](level-2-summary.json) · [Component placements](level-2-disconnected.json) · [Cycle opening and bridge search](bridges-10.json)

### Allowing repeated returns

**Construction-tree theorem.** Begin with the archived 190- and 191-edge paths. Allow facet joining to arbitrary depth, with minimum intermediate length 188 and at most one 188-edge node on each branch. The attainable lengths and numbers of shapes are 188 (6,558), 189 (2,849), 190 (1,042) and 191 (131). The exact maximum in this family is 191. To produce a 192-edge snake, a facet construction must therefore contain an intermediate of at most 187 edges or two 188-edge intermediates on the same branch.

All descendants of an 188-edge node have at least 189 edges and hence are in the Round 299 closed family. Consequently the initial 6,558 shapes exhaust the possibilities for every such node. Between these nodes and the root, any number of joins of at least 189 edges is allowed. The following enumeration performs each such join that has become possible since the preceding level, preserving a source placement for each new path and a source cut for each new facet. The final level adds nothing. Induction on the construction tree gives the upper inclusion, while the recorded placements give the converse.

| Facets available | Required length | New paths | Additional facets |
|---:|---:|---:|---:|
| 22,526 | 188 | 6,558 at 188 | 30,068 |
| 52,594 | 189 | 156 at 189 | 1,023 |
| 53,617 | 189 | 54 at 189 | 298 |
| 53,915 | 189 | 16 at 189 | 115 |
| 54,030 | 189 | 7 at 189 | 49 |
| 54,079 | 189 | 0 | 0 |

The 233 additional paths at length 189 take the total at this length from 2,616 to 2,849. At the 189-edge threshold the joins involving at least one facet outside the original 22,526 give 1,639,835,880 crossing-set matches, 4,404 exact contacts and 2,212 connected placements across all levels. [Last productive level](level-5-summary.json) · [Final level](level-6-summary.json)

A separate enumeration checked all 2,212 connected placements and all 4,194 labelled cuts of the 233 new paths. Of the 2,192 disconnected placements, 1,960 consist of one path and one cycle. The other 232 consist of one path and two cycles. The longest path component has 179 edges. [Independent final census](audit/return-census-6-189-from-22526.json) · [Earliest construction level for each path and facet](audit/return-ancestry-6.json)

### Releasing the ends and rejoining the resulting facets

The 6,558 recognised shapes and the 5,268 windows of the closed paths overlap in 3,591 shapes. Their union gives 8,235 distinct 188-edge segments, each impossible in a 192-edge snake. In particular, a 192-edge path can share at most 187 consecutive edges with any of the 3,789 Round 299 paths. Growing the ends and opening the disconnected placements also supplied further donors. Across these sources and the facet returns, 806 distinct new 189-edge paths were separately regrown. Of these, 194 stop at 189, 601 at 190 and 11 at 191. All 377 resulting 190-edge shapes and all eleven resulting 191-edge shapes were already archived. Together with the original 2,616 shapes, this gives 3,422 explicit 189-edge segments that no 192-edge snake can contain. [End extensions of the closed windows](tips/closure.json) · [Regrowth counts](regrowth.json) · [Regrowth enumeration](regrow.py)

Adding the omitted windows, new endpoint extensions and bridge constructions to the 54,079-facet catalogue introduces 2,292 additional parent shapes and 8,954 additional facets. Joining the resulting 63,033 facets in all relative placements with at least one addition gives 9,948,367 crossing matches at length 192 or above, all with extra contacts. At length 190 or above, 141 of 737,342,081 matches have the prescribed contacts, all disconnected. This calculation covers one join from the expanded catalogue. [Supplementary donors and facet origins](trimmed-all-6.json.gz) · [192-edge joins](trimmed-all-6-return-192.json) · [190-edge joins](trimmed-all-6-return-190.json)

## A necessary omission on one parity

An 188-edge snake has 95 sites of its endpoint parity and 94 of the other parity. **A 192-edge snake must omit at least one of the 95 majority sites of every recognised 188-edge parent, in every isometric placement.** This permits the visiting order and all sites of the other parity to vary. Consequently at least five of the 193 sites of a longer candidate of length 192 lie outside each such 189-site parent.

To see how the finite decision gives the result, suppose the target retained all 95. Its class of this parity would contain 96 or 97 sites. Enumerate all ways to add one or two same-parity sites. On that enlarged set, join two vertices if some opposite-parity site sees exactly that pair. Any candidate path determines a Hamiltonian path in this graph. In the 96-site case, the two ends of the Hamiltonian path must additionally have singleton-neighbour labels to supply the endpoints of the full snake. Conversely, choosing such a Hamiltonian path, its edge labels and any required singleton labels reconstructs the full snake.

The 6,558 parent representatives give 2,154 distinct 95-site sets in the stored coordinates. Two further 95-site sets come from the two parity classes of the earlier 189-edge escape. In the one-addition case the 6,560 labelled families give 1,056,160 proposals and 327 distinct graphs surviving the initial filters. For two additions to the 2,156 distinct original sets there are 27,769,280 proposals and 185 distinct surviving graphs. All were excluded. The 185 two-addition certificates were independently replayed in 349 search nodes. [One-addition audit](free/direct-192-audit.json) · [Two-addition audit](free/double-192-audit.json) · [Parity construction and exclusions](free/README.md)

## Rebuilding the two arms at the centre

Cut a hypothetical 192-edge snake at its central vertex. At least one of the two resulting 96-edge arms must differ from every consecutive 96-edge segment of all 131 archived 191-edge snakes, up to reversal and cube isometry. The two arms need not come from the same donor or occupy different facets. Both start at the central vertex and may use all nine coordinates.

To prove the assertion, place the starting vertex of each candidate arm at zero. A permutation of the nine coordinates gives an induced join if and only if every nonzero vertex of the moving arm avoids the whole fixed arm and all neighbours of its nonzero vertices. Every candidate isometry fixing zero is a coordinate permutation. The calculation first uses the number of available sites at each distance from zero to exclude impossible placements, then assigns coordinates one at a time and applies the exact forbidden-vertex condition. All 4,374 directed 96-edge shapes from the archive occur in the census. None of their 9,568,125 unordered pairs joins. As a positive example, the same calculation gives explicit coordinates for a 190-edge snake built from two 95-edge arms. [Complete arm census](arms/records-0-records-0-0-4374-96.json) · [Explicit 190-edge construction](arms/control-0-control-0-0-192-95.json) · [Coordinate search](arms/Join.cs)

This restriction survives changing one vertex in each donor arm. Replace any single vertex, including the centre or the free tip, by another cube vertex while preserving the induced path in its given order. All replacements can be enumerated by intersecting the neighbours of the positions next to it and removing vertices equal or adjacent to forbidden positions. This gives 33,090 additional rooted shapes. None of the 144,735,660 mixed pairs or 547,490,595 pairs of altered shapes joins. Thus for every 192-edge snake, at least one of its two 96-edge halves differs at **two or more positions** from every directed isometric copy of every archived arm. The two donors may be chosen separately. [One altered arm](arms/changed-all-0-33090.json) · [Two altered arms](arms/changed-both-0-33090.json)

Alternatively, fix one 96-edge arm, grow three new central transitions and allow the remaining 93-edge segment an independent isometry. All 79,982 rooted extensions and 4,296 distal shapes give 343,602,672 pairs. None fits. Consequently if one whole arm of a 192-edge snake is archived, the terminal 93-edge segment on the opposite side must be absent from every archived 191-edge donor. [Three free central steps](arms/asymmetric-3-0-4374.json)

## Global status

The known 191-edge witness and the contributor's audited upper bound give $191\leq a(9)\leq230$. An independent rebuild of the full upper-bound dependency chain remains pending. The finite exclusions here apply to the specific constructions or recognition conditions stated above. [191-edge witness](../../outputs/snake9_witness.json) · [Contributor's proof audit](https://github.com/hironaka-iori/Snake-in-the-box-in-9/blob/3f1316a16c2950387cfbe82376d0d29cfe14cafb/milestones/37-230-feasibility/audit230/final-audit.txt) · [Manuscript build receipts](manuscripts.json)
