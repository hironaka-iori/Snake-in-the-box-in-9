# Induced paths in the union of two parent placements

Place two verified parent paths in the same labelled nine-cube. Their union gives an allowed set of vertices. A candidate may omit any of them, choose either endpoint freely, and visit the selected vertices in any order consistent with an induced path.

Round 21 considered this problem for twelve placements of a 186-edge and a 190-edge parent with prescribed common endpoints. Their unions had 272 to 325 vertices. All twelve six-second decisions at 192 edges with the shared vertices optional remained open. Round 22 separately tried replacing single intervals and tails in a 186-edge path using a 191-edge donor. [Round 21](../../../21-endpoint-recombination/README.md) · [Round 22](../../../22-internal-anchor-donors/README.md)

The current inputs include generated 189-edge parents, saved archive placements from the two-facet census, and the original 190- and 191-edge archives. The literal mode preserves each reported placement. For the independent census it includes both orders of the two facets, since its output labels the canonical half in the opposite order to the primary census. A second mode translates the first vertex to zero and relabels axes by their order of first use, taking the smaller of the two path orientations. Every saved result applies to its stated placements. The source list describes all placements used in that run. The finite catalogue can contain other placements of the same parent shapes.

## Exact decision on one union

For a 192-edge target, the path needs at least 193 vertices. In a union of 198 vertices it can therefore omit at most five. Three restrictions keep this search small.

1. A path lies in one connected component and alternates parity. Discard components too small for the target, even if all their admissible parity counts were attained.
2. If a vertex has at least three neighbours, fixing any three gives an induced three-leaf star. At least one of its four vertices must be omitted. Vertex-disjoint stars therefore require distinct omissions. A vertex of degree one in the current graph can survive only as an endpoint, so all but two of those vertices must also be omitted. A second star packing reserves all such leaves before counting its stars. The leaf bound and this second packing bound can then be added.
3. When a branch remains necessary, choose either three leaves or a three-leaf star. Try deleting each of the three or four selected vertices. Every feasible continuation occurs in at least one child. When the maximum degree falls to two, each connected component is a path or a cycle. The longest induced path in a cycle omits exactly one vertex.

The native solver first checks these bounds for every chosen union. It orders the remaining unions by the deletion budget left after subtracting the largest packing bound. A time or node limit leaves that union open. Every witness must pass an all-pairs Hamming-distance check and must lie in the named union. [Solver](Union.cs) · [Source preparation and witness verification](run.py)

The compressed decision records contain two indices into the parent list, a status code, the number of nodes visited and the slack after the initial packing. A reproducible seed permutes the input order before an optional sample cap is applied independently at each union size and number of archive-sourced parents. The accompanying JSON file lists truncated groups and source hashes. Setting the cap to zero searches all qualifying represented unions within the requested size range, subject to the solver limits.

## First search

The input comprised 4,651 distinct literal parent placements, including 1,119 generated placements and 3,532 archive-sourced placements. Of the parent pairs with between 193 and 205 vertices in their union, 141,420 passed the parity bound. Sampling at most 400 distinct unions per size and source category gave 14,543 distinct unions after deduplication.

The search excluded a path of at least 192 edges in 14,540 unions. It reached its 12,000-node limit on three further unions, each formed by two archive-sourced placements. Every sampled union involving a generated placement was decided. The total was 1,330,749 nodes. This calculation found no longer snake. [Input hashes, settings and counts](literal-pilot.json) · [Decision for each union](literal-pilot-decisions.json.gz)

The three open union indices were 13053, 13162 and 14394. Their pairs of source rows in the independent 190-threshold census were respectively 336 and 342, 333 and 345, and 332 and 345. The pilot manifest records each row's facet order. The retry driver reads those exact source references, checks the saved hashes, and uses the same solver with an increased node allowance. [Source path census](../../../298-facet-reconstruction/join_audit/extended-census-190-0-8278.json) · [Retry driver](retry.py)

The retries exhausted the three remaining unions in 14,456, 16,136 and 16,136 nodes respectively. Thus none of the 14,543 sampled unions contains an induced path of at least 192 edges with either endpoint free. [Completed decisions](literal-retry.json)
