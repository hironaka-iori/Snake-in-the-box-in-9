# Independent audit of the splice search

## Restricting the endpoints of a longest path

Let two induced parent paths occupy opposite facets, and let their entire induced union be the host graph. In each parent mark the original endpoints and all positions at horizontal distance at most two *along the parent* from a vertex incident with an original crossing edge. Some longest induced path in the host has both endpoints marked.

To prove this, a path confined to one parent can be replaced by that entire parent. Consider a longest path using a crossing, and suppose an endpoint \(s\) is unmarked. It is internal to its parent and has no crossing edge. One of its two horizontal neighbours lies on the path and the other, \(w\), is absent. If \(w\) has no further neighbour on the path, appending it gives a contradiction. The site \(w\) is one step from \(s\), so it has no crossing edge. Its other horizontal neighbour \(z\) must therefore lie on the path. The site \(z\), two steps from \(s\), also has no crossing edge. Since its neighbour \(w\) is missing, \(z\) must be the other global endpoint. Adding \(w\) closes an induced cycle, because its only neighbours in the selected set are \(s,z\). Delete a vertex incident to a crossing on this cycle. The result is an induced path of the original maximum length. Its new ends are the opposite copy of a crossing and a horizontal neighbour of that crossing. Both are marked.

For a proposed set of crossing sites, an odd number of crossings requires one endpoint in each facet. An even number requires both endpoints in the same facet. Enumerate the marked endpoint choices allowed by these alternatives. The prefix rule uniquely determines the horizontal edges. Keep a layer choice only when each selected crossing has horizontal degree at most one, every indicated endpoint is incident to an edge and all adjacent selected sites of the layer are joined by the specified horizontal edge. A pair of layer choices also requires that the exact common projections of its site sets are the specified crossings. Its two degree-one vertices then belong to one path component. Any additional cycle components can be discarded when recovering a witness. [Parity theorem](../PARITY.md) · [Independent enumeration](endpoint_parity.py)

The crossing masks and endpoint pairs above give an exact algorithm for the longest deletion-only splice at a fixed relative placement. Applying it to all ten placements of the Carlson self-pair with six to eight original crossings reproduced each longest length obtained by the separate path-extension search. The maxima range from 115 to 159 edges. Two placements attain 159. All ten independently produced paths were checked directly in the nine-cube. [Exact maxima and ten vertex sequences](sparse-parity-maxima.json)

## Independent exclusion at 192 edges

For a proposed crossing at an interior position of a parent, at least one of its two horizontal neighbours must be omitted. The other selected crossing sites cannot be omitted. Among the available horizontal positions, the remaining one or two possible neighbours form an interval. For each parent, process the interior crossings in horizontal order and select the rightmost available neighbour whenever the interval has not yet been hit. This is the exact minimum number of sites meeting every such interval. Indeed, the intervals are ordered by nondecreasing right endpoint, and any first covering site can be moved to the first interval's right endpoint without losing coverage of a later interval.

For the two Carlson parents, length 192 permits five omitted sites. The full intersection histogram leaves 65 relative placements. These positions admit 25,627 proposed crossing sets under the bounds of Round 201. For 25,498 sets the two horizontal minima already require at least six omitted sites. The other 129 sets occur in seven placements. Reconstructing the horizontal edges of both parents from their marked endpoint candidates and those crossing sets produces zero pairs of induced layer selections with at least 193 vertices and exactly the proposed common projections. The 192-edge exclusion for this pair of parents therefore also follows from a calculation independent of the primary branching search. [Per-placement counts](threshold192-horizontal.json) · [Enumeration](horizontal_deletions.py)

## Length 188 and the four-outside-site obstruction

Every degree-three site in the original host must lose either itself or a neighbour, since an induced path or a disjoint union of induced paths has maximum degree two. Ten pairwise disjoint closed neighbourhoods of such sites therefore force at least ten original omissions. For 2,613 of the 2,651 placements that can meet the overlap bound with nine omissions, the archived certificate lists ten such sites. The indices run first through the lower parent and then through the placed upper parent. Their four-site closed neighbourhoods are checked directly for disjointness. [Certificates](star-certificates.json.gz) · [Packing calculation](star_packing.py)

Length 188 permits at most nine omissions. Across the remaining 38 placements there are 133,581 candidate crossing sets. At least one deletion is needed for each original common projection that will not be a crossing. If such a projection is adjacent to none of the selected crossings, its deletion contributes in addition to the horizontal omissions counted above. These lower bounds leave 379 sets. The prefix algorithm admits zero pairs of induced layer selections with at least 189 vertices and the correct intersection. This independently verifies the exclusion at 188 edges for the full pair of Carlson parents. [Remaining placements](threshold188-remainder.json) · [Reconstruction](remaining188.py)

For a 192-edge snake with at most four vertices outside these same parents, deleting those outside sites would leave at least 189 original sites in at most five path components. The same 2,613 packing certificates apply. A forest can have no crossing, so the independent remainder calculation includes the empty crossing set. In the other 38 placements 399 crossing sets survive the elementary omission bounds.

Fix one of those sets. Each unselected original crossing requires omitting at least one of its two copies. Each selected crossing in the interior of a parent requires omitting at least one of its two horizontal neighbours. Prescribed crossing sites must survive. These conditions are exhaustive for eliminating degrees above two with the specified crossing set. A binary branch chooses which of the one or two available sites to omit in each unsatisfied condition. Once the conditions hold, the remaining graph is a union of paths and cycles. Of the site counts of its components, deduct one from each cycle and sum the largest five. This is the greatest number of sites in an induced linear forest with at most five components at that leaf. Every attainable forest is covered by some branch and any further omissions cannot increase its capacity. The largest enumerated terminal capacity is 185. Every 192-edge snake must therefore have at least five vertices outside every such pair of placed parents. The same applies to longer snakes by taking a 192-edge subpath. [All 38 remainder decisions](four-outside-evidence.json) · [Independent binary omission search](outside_cover.py)

## Relative placement totals and witnesses

The [receipt audit](prefix_audit.py) checks that every saved witness is induced, lies in the two prescribed parents after the reported isometry, has the recorded two lists of omitted positions, and is reconstructed exactly from its endpoints and crossing sites. The recorded control donor pair also supplies a 191-edge identity placement directly. Each completed permutation contributes precisely \(2^n\) placements and total intersection \(|A||B|\) over those translations; this also checks incomplete files.

The audit computes a third binomial moment for each complete overlap histogram. Write \(T_A(s)\) for the number of unordered triples in parent \(A\) with sorted distance triple \(s=(x,y,z)\). Let \(u=(x+y-z)/2\). For one chosen correspondence of three ordered sites the number of cube isometries is

\[
 u!\,(x-u)!\,(y-u)!\,(n-x-y+u)!.
\]

The four factors permute coordinates with the four possible membership patterns in the two difference sets from an origin. The number of distance-preserving correspondences of an unordered triple is six, two or one when all three distances are equal, precisely two are equal or all are different. Multiply by this number to obtain \(K(s)\). Double-counting pairs of coincident triples gives

\[
 \sum_g \binom{|A\cap g(B)|}{3}=\sum_s T_A(s)T_B(s)K(s).
\]

The result is 93,871,682,376 for the Carlson self-pair. It is 78,066,347,136 for the control pair. The archived per-placement overlap was also recomputed directly for each of the 65 entries at 192, the 2,651 entries at 188 and the ten sparse placements. Per-permutation or per-placement decisions for a target are summed and compared with the native ledgers. [Witness, histogram and coverage reports](prefix-evidence.json)

An integer Walsh transform independently computes the intersection size for every translation under each of the 40,320 coordinate permutations. This reproduces all 10,321,920 sizes for the Carlson self-pair. It recovers the exact candidate placement lists at overlaps at most 8, 11 and 19, as well as the per-permutation candidate counts at length thresholds 184 and 175. [Placement-level audit](eight-placement-evidence.json) · [Computation](eight_placements.py)

## Eight-dimensional boundary with optimal seven-dimensional parents

Table 4.1 of Palani's thesis (PDF page 34) gives twelve directed classes of 50-edge snakes in the seven-cube. The coordinate words and vertex lists in Tables 5.1–5.2 were re-extracted from the original PDF with SHA-256 `2b803826b0b33fac4cc892c9ec26cb970ec09729b47e4e2735d531b17315da90`. They match the twelve previously archived words and paths. Isometry and reversal give six classes. [Primary source](https://ai.uga.edu/sites/default/files/inline-files/theses/palani_ananta.pdf#page=34) · [Published sequences and extracted data](../../270-optimal-seven-dimensional-arms/palani-q7.json)

The audit independently recomputes all overlap sizes for every one of the 21 unordered pairs. An integer Walsh transform of the two cube indicators evaluates all 128 translations at once for each of the 5,040 permutations. Its histograms and candidate count under each separate permutation agree with the primary search across all 13,547,520 placements. Of these, 8,669,746 meet the overlap condition for 91 edges. The primary deletion search examined the surviving placements and excluded all of them. The 90-edge example comes from two copies of Palani-7, with coordinate permutation \((1,0,5,3,6,2,4)\) and translation 91 in the published normalisation. Six sites are shared before deletion. It omits nine lower-parent and two upper-parent sites and has four crossings. The prefix calculation independently reconstructs its 90 edges. Thus the exact maximum for deletion-only constructions from two optimal seven-dimensional parents is 90, using the primary native decisions for the 91-edge upper bound. [Independent coverage and 90-edge path](seven-boundary.json) · [Independent transform and class audit](seven_boundary.py)

At the particular six-overlap placement attaining 90, the endpoint enumeration independently gives exact maximum 90. The same algorithm applies to all 499 placements having at most five shared projections, giving the following exact maxima. Their attainable lengths include every possible number of crossings.

| Original common projections | Relative placements | Greatest attainable length |
|---:|---:|---:|
| 2 | 37 | 82 |
| 3 | 47 | 76 |
| 4 | 159 | 86 |
| 5 | 256 | 79 |

No placements have smaller overlap. Thus reaching 87 edges already requires at least six common projections, and six suffice for the 90-edge optimum. Restricting each parent pair to the placements of minimum overlap for that pair gives 82 placements altogether; the largest attainable length among them is 82. [All 499 independent maxima and witnesses](seven-low-overlap.json.gz) · [Pairwise minimum-overlap placements](seven-minimum-overlap.json)

### Shorter parents in the 97-edge constructions

Each of the 17 one-crossing 97-edge constructions from Round 270 joins a 50-edge optimal parent to a 46-edge partner. All 17 shorter partners have different transition words up to isometry and reversal. Exhaustive extension at both ends, while preserving the given interval, shows that four cannot be extended at all and the other thirteen can reach exactly 47 edges. Thus none of these 46-edge partners occurs as an interval of any 48-edge seven-dimensional snake. Nevertheless the partners give 97-edge joins, seven edges beyond the maximum possible with two optimal parents. In the same census the 36 one-crossing 96-edge examples have partners of 45 edges. Their exact maximum containing lengths are 45, 46 and 47 in seven, fifteen and fourteen examples respectively. [Independent extension results](shorter-partner-evidence.json) · [Exhaustive regrowth](shorter_partners.py) · [Original constructions](../../270-optimal-seven-dimensional-arms/q8-primer-arms.json)

For the four placements that survive the five-outside-site relaxation, the binary omission search also provides all maximal carrier sets reached by its branches with sufficient forest capacity. The archived masks index the 198 donor vertices explicitly. A carrier can require additional deletions before becoming an exact forest. For permutation rank 16,328 and translation 130 all 144 recorded carriers already have exactly 188 sites. [Carrier masks](five-carriers.json.gz) · [Generation](five_candidates.py)
