# Recovering the horizontal edges from the crossings and endpoints

Let two induced paths in a graph occupy opposite copies of that graph in its Cartesian product with a single edge. A deletion may remove any vertex from either path. Fix the placed, ordered parents, two distinct proposed endpoints of a surviving snake, and the set of projections at which it crosses between the copies.

**Reconstruction theorem.** These data specify at most one surviving snake, up to reversal. In each parent mark its proposed endpoints and the sites of the proposed crossings. A vertex that is both is marked twice. The horizontal edge following a vertex of the parent is present exactly when its prefix, including that vertex, contains an odd number of marks. Each whole parent must have an even number of marks.

**Proof.** Cut a parent between two successive vertices. The sum of degrees in the entire snake at vertices in the prefix is odd precisely when it contains an odd number of global endpoints. Horizontal edges internal to that prefix contribute twice. Every crossing in the prefix contributes once. Its only possible remaining edge is the one horizontal edge leaving the prefix. Reducing the sum modulo two gives the stated rule. Applying the same count to the full parent yields the evenness condition. Every surviving vertex of a positive-length path is incident to a surviving edge, so the edges recover its vertex set. This also covers an isolated surviving vertex in a facet whose sole incident edge is a crossing. The union of recovered horizontal edges and the prescribed matching edges must be a single path and contain every ambient edge between its incident vertices. These two direct conditions, together with the specified endpoints and placement, are sufficient as well.

For example, fixing one crossing and two endpoints in opposite facets prescribes the parent interval from each endpoint to that crossing. A second common projection on those intervals creates a chord. For several crossings the prefix rule makes the same decision without guessing their order along the final snake. It applies to arbitrary relative cube isometries and deletions on both facets.

The same argument works for two host **forests**. For any horizontal edge, delete it in its tree and count both kinds of mark on either resulting side. The edge survives exactly for odd parity. The even-mark condition is required separately in every tree. For a host containing a cycle, horizontal edge sets with the same boundary can differ on that entire cycle. The forest hypothesis is what makes reconstruction unique.

## Counting deletion blocks

Assume both parents retain at least one vertex and let $h_i$ count maximal deleted blocks touching neither end of parent $i$. The two facets contain $h_0+h_1+2$ surviving runs. Contract each run in the final snake to a vertex. The contracted graph is again a path, and its edges are exactly the crossings. Hence the number of crossings is $h_0+h_1+1$, and $|h_0-h_1|\leq1$. If $I$ is the original number of common projections and $m$ counts distinct common projections erased in at least one facet, then

$$
m+h_0+h_1=I-1.
$$

With $d$ deleted vertices this gives $I\leq2d+1$, since $m\leq d$ and $h_0+h_1\leq d$. The overlap bound and an equivalent edge-count identity were established in [Round 201](../201-crossing-deletion/MATHEMATICAL_NOTE.md). The prefix reconstruction also checks the geometry and connectivity that the counting bound alone leaves undecided.
