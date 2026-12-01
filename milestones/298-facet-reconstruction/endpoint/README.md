# Occupancy search with the opposite facet fixed

Consider a path of length at least two. Its fixed occupied vertices in one facet induce path components. In a facet an outside vertex has exactly one possible neighbour across the fixed coordinate. The twin of each internal occupied vertex is forbidden, and the twin of each isolated occupied vertex is required. Each isolated vertex of the fixed facet is then a global endpoint. For a degree-one vertex in that facet, omitting its twin makes the degree-one vertex another global endpoint. Thus the combined number of isolated fixed vertices and omitted degree-one contacts is at most two.

The native search stores the mutable facet and contracts each component of the fixed facet to one vertex. It tries the remaining degree-one contacts first. Once two global endpoints are forced, every undecided contact of this type must be selected. The search propagates degree constraints on the mutable side, rejects a cycle in the selected graph, and rejects separated mandatory components. It bounds total length by the number of available vertices of each cube parity. A donor's selected sites affect the branching order. Both branches remain present in every completed exclusion.

An exclusion records a binary tree in preorder using full cube vertex labels and a leaf marker of \(-1\). The first child selects the split vertex and the second omits it. The [independent verifier](../../297-bridge-48/patch_audit.cs) uses the entire cube, with every frozen site set to its actual occupied or unoccupied state. It reconstructs the contradictions at the leaves and checks both children at every split. A search interrupted by its node limit has status \(\mathrm{open}\). A witness is an explicit vertex sequence checked for distinctness, all successive edges, absence of chords and exact frozen-facet occupancy.

Use the single guarded worker for these commands, run one at a time.

~~~text
endpoint/run.py solve archive --target 192 --start 0 --count 120 --nodes 1000
endpoint/run.py audit archive --target 192
~~~

The representative numbers refer to the [Round 297 face catalogue](../../297-bridge-48/faces-archive.json). The search skips previously certified exclusions at the chosen threshold or below. For an individual selection, pass comma-separated representative numbers with `--ids`. For the eight-dimensional control use group `controls` and target 98. The `--include-prior` option permits a direct comparison with already settled controls.
