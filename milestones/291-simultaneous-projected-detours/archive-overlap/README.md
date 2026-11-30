# Keeping all but a few vertices of an archived snake

All 131 archived donors exclude length at least 192 when up to three old vertices may be omitted. The native calculation covered 154,554,979 donor–deletion choices. A second full-cube calculation retained no mandatory vertex, bounded the number of omissions by three and searched for at least 193 selected vertices with path degrees. Each of its 131 exclusions was independently certified. [Totals](summary.json) · [Vertex-set formulation](certify.py) · [Certificate archives and receipts](certificates) · [Independent inventories](aggregate.py)

In the second formulation an outside vertex can be excluded before solving if it touches more than five old vertices. It may also be excluded if four disjoint triples of old vertices would each need a deletion. Such a triple consists of an internal old neighbour of the outside vertex and that neighbour's predecessor and successor. Keeping all three and inserting the outside vertex would give the old neighbour degree three. These restrictions follow from the omission limit and the induced-path degree condition.

Let \(P=(p_0,\ldots,p_{191})\) be one of the 131 archived 191-edge snakes. For each set \(D\) of at most three indices, require a candidate snake to contain exactly the old vertices whose indices lie outside \(D\). Any number of vertices outside the old path may be used. The retained vertices may occur in any order and the endpoints are free. A path with at least 192 edges must use at least \(|D|+1\) outside vertices. A path using more is also included.

## Which new vertices can participate?

For each outside vertex \(v\), record every old index \(i\) for which \(p_i\) is a cube neighbour of \(v\). After deleting \(D\), at most two such neighbours may survive. For each surviving old neighbour at an interior index \(i\), at least one of \(i-1,i+1\) must have been deleted. Otherwise adding \(v\) would give degree three at \(p_i\). These conditions are necessary and sufficient for adding this single vertex while keeping maximum degree at most two. Connectivity and simultaneous additions are handled later.

The single-vertex conditions persist upon further deletions. Every inclusion-minimal satisfying deletion set is therefore contained in the union of the contact indices and their adjacent old indices. The [native enumeration](Overlap.cs) enumerates all such minimal sets of size at most the chosen bound. It marks the outside vertex as available for every superset of a minimal set. Deletions are indexed without collisions by their cardinality and the combinatorial number system. The [independent inventory](search.py) chooses the zero, one or two old neighbours that remain, obligatorily deletes all other contacts, and satisfies each remaining interior degree restriction by either allowable adjacent deletion. The resulting minimal sets, encoded in the same index system, must agree for every outside vertex.

## Combining the additions

The surviving old path splits into at most four intervals. For a nonsingleton interval only its endpoints can meet new vertices. An endpoint without such a neighbour is forced to be a global path endpoint. A singleton with just one possible neighbour is likewise forced. If an interval has no possible outside neighbour, no connected longer path can contain it and an outside vertex. More than two forced endpoints also excludes the deletion. The search then discards every outside vertex disconnected from the first old interval even when *all* available vertices are allowed. Each old interval must belong to that component.

For the remaining outside candidates, the enumeration considers subsets in an explicit order. Starting with the old intervals, it incrementally tracks degrees and connected components. Adding a vertex cannot repair degree three or a cycle already present in the induced graph, so those cases stop. A connected selection with maximum degree two, no cycle and at least 193 vertices is a witness. The saved vertex order is independently checked for distinctness, the required overlap, and the Hamming distance of every pair. If no witness exists, the total number of deletions exhausted at size \(d\) must equal \(\binom{192}{d}\).

## Reproduction and scope

From the repository root, this command covers donor zero with a maximum of three omissions.

```powershell
python -B milestones/256-two-exchange-parents/run.py milestones/291-simultaneous-projected-detours/archive-overlap/search.py 3 0 1
```

The upper donor index is exclusive. The interval from 0 to 131 covers the entire archive. Each completed donor has an individual decision file in the directory for its chosen omission bound. The first witness stops the batch. Appending `--audit-only` rechecks each requested recorded donor, its input digest, the complete independently derived outside-vertex inventory digest, deletion counts and any positive vertex sequence. Reproducing the full subset exclusion also requires the native enumeration. The method assumes no bound on the number of insertions, the order of the surviving vertices or their locations along a candidate. Its restriction is the number of old vertices omitted.
