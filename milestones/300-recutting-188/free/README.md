# Reconstructing a path from one parity class

An 188-edge snake occupies 189 vertices. The parity of its endpoints contributes 95 vertices, and the other parity contributes 94. A 192-edge snake occupies 97 vertices on its endpoint parity and 96 on the other. The direct construction takes the original 95 vertices and adds any one of the 161 unused vertices of the same parity. This set of 96 is the proposed minority class of the longer snake. Both new endpoints, the path order and the entire other parity class are free. For a 189-edge parent, both parity classes have size 95 and supply candidates.

Let $S$ be a proposed parity class. For every vertex of the opposite parity, count its neighbours in $S$. A vertex with exactly two neighbours can connect that pair in a path. A vertex with exactly one neighbour can supply a global endpoint. Join a pair in a graph on $S$ whenever it has at least one such connecting vertex. An ordering visiting all of $S$ exactly once is feasible precisely when it is a Hamiltonian path of this graph and its ends admit the required number of endpoint vertices. Interleave one connecting vertex per edge of the order, then attach the chosen endpoint vertices. Each connector touches only its designated pair, and vertices of the same parity introduce no chords. This is the fixed-parity construction of Rounds 232, 244 and 245. [Minority contraction](../../232-minority-contraction/MATHEMATICAL_NOTE.md) · [Free endpoint reconstruction](../../245-free-endpoint-reconstruction/README.md)

With $s$ fixed vertices and $k$ attached endpoint vertices, the length in edges is $2(s-1)+k$. For $s=96$, the cases $k=0,1,2$ give 190, 191 and 192 edges. Distinct opposite vertices can connect the same pair in $S$. The constructive search retains these choices and checks recovered snakes against all 1,173 archived shapes at lengths 190 and 191.

Adding $x$ to the support changes the neighbour count only at the nine opposite vertices adjacent to $x$. A previously eligible connector touching $x$ ceases to be eligible. A former singleton neighbour touching $x$ becomes a connector to $x$. If the original support had no singleton neighbours, the new vertex is isolated in every one-vertex extension. The native filter updates the graph degrees and eligible ends after each addition or removal. The Hamiltonian search rebuilds the graph directly from cube adjacencies for every surviving support. A positive path is checked by all unordered pairs of positions. [Incremental filter](Support.cs) · [Hamiltonian search and lifting](lift.py) · [Independent direct-family audit](audit_direct.py)

The primary pass uses all one-vertex additions. Wider passes can add two vertices or omit one old vertex before adding others. Any bound on the number of support choices, Hamiltonian search nodes, orderings, label assignments or elapsed time is recorded in the result. An unfinished family supplies no exclusion for its unexamined cases.

## The full 95-to-96 decision

Each of the 6,558 188-edge parents supplied its 95-site endpoint parity class. Both parities of the previously returned 189-edge path supplied two more. The 6,560 labelled original supports gave 2,156 distinct occupied sets and 1,056,160 labelled one-vertex enlargements. The degree and eligible-endpoint conditions left 856 labelled enlargements, representing 327 distinct enlarged supports. None admits the required Hamiltonian path. The separate construction rebuilt its singleton and pair labels with cube-neighbourhood bitsets and recorded degree-propagation exclusion trees for the remaining cases. [All labelled families](direct-192.json) · [Independent classifications and trees](direct-192-audit.json)

Consequently, a 192-edge snake whose endpoints lie on the other parity from those of a given 188-edge parent must omit at least one of that parent's 95 majority vertices. This holds for every one of the 6,558 parents and its images under cube isometries.

At threshold 190, a bounded pass permitted different numbers of support insertions and deletions. It counted 59,597,640 labelled supports in completed families, explored 8,126 Hamiltonian orderings and reconstructed 12,652 paths. Every reconstructed path had the canonical transition word of an archived path. The time, order and node limits leave this search incomplete. [Construction record](lift-190-pilot.json)

## The full 95-to-97 decision

When the fixed 95 vertices have the endpoint parity of a proposed 192-edge path, that path must contain exactly two more vertices on the same parity. For each original support there are $\binom{161}{2}=12{,}880$ choices. The 97 vertices must be spanned by a Hamiltonian path of the private-pair graph. Either end of this Hamiltonian path is a genuine cube endpoint, so no endpoint label is required.

| Source | Labelled 95-site supports | Distinct original 95-sets | Single additions by source occurrence | Double additions by distinct original set | Double additions surviving the graph filters |
|---|---:|---:|---:|---:|---:|
| 6,558 new 188-edge parents | 6,558 | 2,154 | 1,055,838 | 27,743,520 | 261 |
| Previously escaped 189-edge path, both parities | 2 | 2 | 322 | 25,760 | 0 |
| Total | 6,560 | 2,156 | 1,056,160 | 27,769,280 | 261 |

The 261 surviving cases comprised 185 distinct final 97-sets. All their Hamiltonian decisions were exclusions. An independent program checked every pair of additions by updating the nine labels opposite each changed vertex. It found the same 261 survivors and replayed all 185 exclusion trees, containing 349 nodes. [Complete pair census](double-192.json) · [Exclusion trees](double-192-trees.jsonl.gz) · [Independent replay](double-192-audit.json)

**Omission theorem for the 188-edge parents.** For every one of the 6,558 parents, every 192-edge snake omits at least one of the parent's 95 majority vertices and uses at least five vertices outside the parent. Indeed, retaining all 95 would require a 96-site minority or a 97-site majority containing them, and the two censuses exclude both cases. The parent has 189 vertices and the candidate has 193. A common set of at most 188 vertices therefore leaves at least five candidate vertices outside the parent.

For the supplemental 189-edge path, every 192-edge snake omits at least one vertex of *each* original parity, because both of its 95-site classes were checked in both target orientations. All these conclusions extend to isometric images. In a longer snake they apply to every consecutive 192-edge subpath.

## Releasing an original site of a surviving support

The 327 surviving 96-sets and the 185 surviving 97-sets passed the elementary degree and endpoint conditions before their Hamiltonian exclusions. For each such set, identify all original 95-sets it contains. Remove any one vertex belonging to at least one of those original sets and add any previously absent vertex of the same parity. All opposite-parity labels, endpoints and path orders are free again. This construction covers a specified family of single exchanges around 512 supports.

All 7,792,120 labelled exchanges were searched at 192 edges. The filters left 5,361 distinct candidate supports, with 640 repeated descriptions. The Hamiltonian exclusion trees contain 7,647 nodes. None of these exchanges gave a 192-edge path. [Complete exchange ledger](exchange-192.json) · [Exclusion trees](exchange-192-trees.jsonl.gz)

A 35-second construction pass at 190 edges completed 70 of the 512 supports and 1,065,778 labelled exchanges. It produced 1,797 labelled lifts of archived 191-edge paths and 3,662 of archived 190-edge paths. The saved controls include an explicitly checked path at each length. These counts allow repeated shapes. The search found no unarchived lift before its time limit. [Actual paths and bounded search record](exchange-190.json)

## Changing an arm near the midpoint

There are 4,374 directed 96-edge arm shapes among the 131 archived 191-edge donors. The fixed-arm join examined all 9,568,125 unordered pairs and every admissible relative permutation of coordinates. No two of those shapes can form a 192-edge snake at a common midpoint. Hence any such snake must have an unarchived 96-edge arm in at least one direction from its midpoint. [Complete fixed-arm search](../arms/records-0-records-0-0-4374-96.json)

One can keep the first arm entirely and retain a long distal segment from a second donor while changing its first $k$ edges from the midpoint. Direct the fixed arm from its outer end to the midpoint, then append any $k$ cube steps keeping the extended path induced. At the new endpoint join any directed archived segment of length $96-k$, under every relative coordinate permutation. Translation is determined by the new attachment site. The two rooted pieces now have lengths $96+k$ and $96-k$. The search permits the entire distal segment to move relative to the original midpoint. A valid placement gives a path of exactly 192 edges. Conversely, any target with these two retained pieces is recovered by taking its $k$ intervening transitions. This differs from changing a few occupied sites in their original positions.

Each extended directed shape determines its original 96-edge arm by deleting its first $k$ edges when viewed from the new attachment site. Consequently distinct directed original arm shapes cannot generate the same extended directed shape. Within each original shape, the construction identifies equivalent new sequences before trying all distal segments. The program offers $k=1,2,3$ and batches the extended arms. [Central reconstruction](../arms/asymmetric.py)

| Free central edges | Extended arm shapes | Archived distal shapes | Pairs searched | Result |
|---:|---:|---:|---:|---|
| 1 | 8,458 | 4,348 at 95 edges | 36,775,384 | [None](../arms/asymmetric-1-0-4374.json) |
| 2 | 24,954 | 4,322 at 94 edges | 107,851,188 | [None](../arms/asymmetric-2-0-4374.json) |
| 3 | 79,982 | 4,296 at 93 edges | 343,602,672 | [None](../arms/asymmetric-3-0-4374.json) |

Consequently, if one 96-edge arm of a 192-edge snake occurs in the 191-edge archive, the outermost 93-edge segment of its other arm cannot occur in any archived 191-edge donor, in either direction and under any cube isometry. The conclusion concerns a directed segment beginning three edges from the midpoint. It places no restriction on an arbitrary internal 93-edge segment elsewhere on that arm.
