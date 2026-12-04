# Rebuilding two separated intervals together

Start with a verified snake \(p_0,\ldots,p_m\). Choose two disjoint stretches of edges, with endpoint indices \(l<r\le a<b\), and retain the exterior vertices, including all four endpoints. The two intervals may share the vertex \(p_r=p_a\) when \(r=a\). Rebuild both intervals by arbitrary induced paths and permit either interval to grow or shrink. In a three-connection construction, the interval between the old ports may now use any route, including one that replaces both original translated ports. Each inverse certificate from Round 314 specifies the corresponding two stretches on its long target. Indeed the retained outer arms coincide in the donor and target away from the three old connections. Dropping the two translated waypoints therefore contains every four-connection reconstruction of that placement.

## Bound from separating vertices and parity

Let \(F\) be the set of retained vertices, and let \(p,q\) be the endpoints of one gap. Define \(G\) as the cube induced by \(p,q\) together with the unoccupied vertices having no neighbour in \(F\setminus\{p,q\}\). Every feasible gap path lies in \(G\). Within it, two nonconsecutive vertices must have distance at least two. Restricting attention to shortest paths in \(G\) suffices to decide individual reachability, since a shortest path has no chord. Joint reconstruction requires the interiors of the two chosen paths to be disjoint and nonadjacent.

Decompose \(G\) at its cut vertices. Its blocks are the maximal biconnected subgraphs, counting each bridge as a two-vertex block. For connected endpoints, the incidence tree between blocks and vertices has a unique route from \(p\) to \(q\). A simple path must visit its intervening cut vertices in order and cannot visit a block off the route: doing so would require repeating the separating cut vertex. Within each route block \(B\), denote the entry and exit by \(u,v\). Any induced \(u,v\)-path in each of the route blocks concatenates to an induced \(p,q\)-path. An unintended edge between distinct block interiors would put these blocks on a cycle through their cut vertex. Thus the *exact maximum* for one gap is the sum of the exact block maxima.

If \(u\) and \(v\) are adjacent, the only induced choice in their block is that one edge. Otherwise, write \(n_0,n_1\) for the numbers of sites of the two cube parities in \(B\). Bound its path length by

\[
\begin{cases}
 2\min(n_0,n_1)-1,&u,v\text{ have opposite parities},\\
 2\min(n_i-1,n_{1-i}),&u,v\text{ both have parity }i .
\end{cases}
\]

These bounds count the available sites of each parity along an alternating path. They are sharp from the two counts alone among bipartite graphs: one may take an alternating path of that length, with any surplus sites placed off it. For a particular cube block the count may exceed the true maximum. Summing along the block route gives a safe upper bound, independent of any search budget.

Every internal cut vertex on the route is compulsory. Its closed neighbourhood can be removed from the other gap's possible internal sites. Recompute the two routes after each such deletion, until neither changes. This preserves every joint reconstruction, including when the gaps share a retained endpoint. If the sets of remaining eligible internal vertices of the two gaps are disjoint and nonadjacent, every pair of individual induced gap paths can be combined. In that case the joint maximum is the sum of the two independent maxima and the length of the retained edges.

The [enumeration](bridges.py) uses both block bounds and the size of the union of the surviving route vertices. It then traverses the smaller route first, extending only by vertices with no nonconsecutive contact. Once that path is chosen, it removes its interior vertices and their neighbours from the other route. Every specimen meeting the target is rebuilt and checked against the induced cube adjacency at every vertex. Cases exceeding a specified search budget are recorded separately.

## Constructive comparison in the eight-cube

Donor 1 in the seven-donor eight-cube catalogue has 90 edges. Removing the interiors of intervals \([22,24]\) and \([28,31]\) and jointly redrawing both gives an induced 98-edge snake. The retained pieces match Carlson's target outside its intervals \([22,24]\) and \([28,39]\). The construction was checked at every occupied cube vertex. [Explicit 98-edge path](eight-0-7-to98-cap100000.json) · [Original donor catalogue](../314-releasing-an-arm-vertex/inverse/eight98-0-2-donors.json.gz)

## The 192-edge search

The 26,764 shorter even donor shapes from Round 314 gave 26,750 distinct combinations of a source 190-edge path and two intervals in its chronology. An equality check on the three retained pieces relates each donor to the proposed pair of intervals on its target. A second implementation uses direct cube neighbours and counts reachable vertices on each parity as the paths are extended. Its eight-dimensional run independently attained 98. In the nine-cube 6,712 placements were exhausted without a 192-edge path. A further 20,038 reached the limit of 1,000 search states per placement. The full computation visited 21,001,310 states. [Nine-cube search summary](native-even-0-26764-to192-cap1000.json) · [Decision for each placement](native-even-0-26764-to192-cap1000.tsv) · [Eight-cube witness](native-eight-0-7-to98-cap10000.json) · [Traversal](TwoPaths.cs) · [Independent vertex verification](native.py)

To propagate the finite decisions, translate the first retained vertex to zero and record the coordinate columns of the three ordered pieces. Two arrays with the same three lengths are equivalent under a cube isometry if and only if their multisets of coordinate columns agree. Compare also the reversed sequence. This gives 26,740 classes among 26,750 placements. On the same target a completion for two intervals also completes any two larger intervals containing them in order, by retaining the intervening old segments inside the new gaps. Closing the exclusions under both implications adds no cases to the 6,712 direct exclusions. [Canonical columns and interval comparisons](transfer.py) · [Counts](transferred.json)

## Possible extension after Round 319

A 190-edge donor meets its two parities in 96 and 95 sites. Allow all bridges, permit their lengths and order to change, and retain only the set of donor sites on one chosen parity. A 192-edge target must contain 97 sites on its endpoint parity and 96 on the other parity. Accordingly the 96-site donor set would need zero or one further site of that parity, and the 95-site donor set would need one or two. Each candidate support can be fed into the existing exact opposite-parity reconstruction, with the orientation of the endpoints specified. This includes paths with arbitrarily many separated changes that preserve the selected parity. Check first whether the four-deletion theorem against the 191-edge archive already excludes a source support in some placement. The remaining supports of the 1,042 length-190 donors would supply the search inputs. [Parity completion theorem](../310-recombining-missing-face-snakes/parity/README.md) · [Four-deletion theorem](../311-changing-a-parity-class/README.md)
