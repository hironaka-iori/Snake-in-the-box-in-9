# Round 298. Recognising archived snakes from one coordinate split

**Theorem.** Let $P$ be a snake in $Q_9$ with at least 190 edges. Take the 8,278 occupied facet shapes arising from all 1,042 archived 190-edge snakes and all 131 archived 191-edge snakes. The following conditions are equivalent.

1. Up to a cube isometry and reversal, $P$ is one of the 1,173 archived snakes of 190 or 191 edges.
2. For at least one coordinate of $Q_9$, both occupied facets of $P$ belong to the catalogue, up to independent eight-dimensional cube isometries.
3. Both facets belong to the catalogue in each of the nine coordinate splits.

Consequently, any longer snake, and also any unarchived 190- or 191-edge snake, has at least one facet outside the catalogue in every coordinate direction. This counts at least nine of its eighteen facet occurrences. Several occurrences can have the same shape. [Full count and paths](join_audit/extended-census-190-0-8278.json) · [Catalogue and explicit source maps](join_audit/extended-corpus-audit.json)

## Construction and finite proof

An occupied facet is an induced forest of disjoint paths, including possible single vertices. Place two such forests in opposite halves of $Q_9$, allowing independent shapes and orientations. Write the labels in both halves as eight-bit strings. A crossing edge exists exactly at a label occupied on both sides.

Every component of either forest must meet a crossing. An internal vertex of a component already has two neighbours in its facet and cannot cross. An isolated vertex must cross and consumes one global endpoint. For each longer component either both ends cross, or one crosses and the other is a global endpoint. In particular, if a facet forest has $b$ components and uses $h$ of the global endpoints, it has $2b-h$ crossings. The two sides together use two global endpoints.

Enumerate the possible crossing labels on both sides. For each relative facet isometry taking one proposed crossing set to the other, compute the intersection of the *entire* occupied sets. A further intersection produces an additional edge. If the intersection is exact, check that the whole graph is a single induced path. Equivalently, the two partial matchings of crossing labels must form a single alternating path. Parallel matching edges form a cycle. The [matching criterion and its counting proof](endpoint/alternating-matchings.md) include single crossings and singleton forest components.

The catalogue covers all $1{,}173\cdot18=21{,}114$ labelled input facets. An independent calculation checked each map and distinguished the 8,278 representatives. For the decision at length $L$ or above, candidate pairs needed at least $L+1$ occupied vertices between them. Two programs filtered the endpoint choices using different distance invariants, checked every surviving map and obtained the following identical totals.

| Lower threshold in edges | Maps aligning the proposed crossings | Maps with exactly those crossings | Connected induced paths | Inequivalent path shapes |
|---|---:|---:|---:|---:|
| 192 | 98,172,543 | 0 | 0 | 0 |
| 191 | 587,979,019 | 2,131 | 1,406 | 131 |
| 190 | 1,532,121,975 | 16,556 | 12,382 | 1,173 |

The 1,406 placements at threshold 191 came from 1,173 unordered pairs of catalogue classes. Every witness was identified with an archived path by a coordinate permutation, a translation and an optional reversal. Every archived shape was recovered. At threshold 190, 10,976 placements gave 190-edge snakes. Their 1,042 shapes were exactly the archived 190-edge shapes; the remaining placements gave the same 131 shapes of length 191. Having one catalogue split therefore implies membership in the 1,173. By definition an archived shape has catalogue facets in all nine directions. This proves the equivalences. The theorem concerns a catalogue of occupied facet sets; it does not assume the archive contains all 191-edge snakes. [Primary census](join/extended-191-census.json) · [Independent 192 decision](join_audit/extended-192-0-8278.json) · [Independent 191 census](join_audit/extended-census-191-0-8278.json) · [Independent 190 census, witnesses and source hashes](join_audit/extended-census-190-0-8278.json) · [Nine primary source ranges](join/extended-190-harvest64.json) · [Source bank and original construction research](https://github.com/Math-AI-Caltech/Snake-in-the-Box)

Repeated recombination has the same restriction if every new parent has at least 190 edges. Starting with the archived parents, any successful join at that length is itself archived by the theorem. Induction gives the same conclusion for every subsequent join. Passing through a shorter unarchived parent can introduce a new facet shape.

## The threshold is sharp

**Exactly 189 edges is the greatest length at which a single join of catalogue facets can produce a snake with a new facet shape.** The 190-edge census gives the upper bound. For the construction, join catalogue classes 117 and 2650 as the two halves perpendicular to coordinate 8. These classes come respectively from the labelled donors 191-10 and 190-230. The resulting 189-edge path has 190 distinct vertices, consecutive adjacency and no other adjacency.

Now split the same path in coordinate 0. Its 0-facet has 102 occupied sites. At Hamming distances 1 through 8, the numbers of unordered pairs of occupied sites are respectively 87, 632, 1,201, 1,266, 1,195, 627, 114 and 29. None of the 8,278 catalogue shapes with 102 sites has this list. Since coordinate permutations and bit flips preserve all these numbers, this facet is new up to every cube isometry. The same check distinguishes eight facets of the path. [Ordered witness and distance counts](join/descent-witness.json) · [Verifier](join/descent_witness.py)

All 64 distinct 189-edge constructions in the sample have at least two previously unseen facet occurrences. Together they supply 264 new shapes across 426 occurrences. The search then permitted each of these shapes to join any of the original 8,278 or another of the 264. For a 192-edge target, all 884,925 placements matching the required crossing sites created at least one further contact. Only the first 64 distinct 189-edge parents were collected; other parents at this level remain available. [64 complete paths](join/extended-189-harvest64.json) · [New facet catalogue](join/descent.json) · [Second-stage search](join/descent-192-near2.json)

## The eight-dimensional control

Let the two donors be the initial and final 96-edge windows of Carlson's 98-edge snake in $Q_8$. In coordinate 1, the first window contains the whole occupied 0-facet and the second contains the whole occupied 1-facet. Joining those two shorter-donor facets recovers the 98-edge path. Coordinates 2 and 6 also work. Thus recombining facets from shorter donors can reach the optimum in the lower dimension. [Coordinate choices and ordered witness](conclusions.json)

## Constructive searches beyond the two-facet catalogue

- At the 192 threshold, the larger catalogue produced 250 placements forming a single walk with just one extra adjacency once the intended crossings were specified. In 231 the extra edge touches a global endpoint. In 19 both ends of that edge are interior to the walk. The latter are 19 different shapes. None is an induced path. [Walks, chords and complete counts through three extra adjacencies](join/extended-192-near3.json)
- Around each of those 19 interior chords, three reconstructions released neighbourhoods of both chord sites and trimmed both path ends. All 57 fixed retained sets exclude a 192-edge path, even with new vertices allowed anywhere in $Q_9$. In case 727 the broadest release retains a single interval of 148 edges. This interval cannot occur in any snake of at least 192 edges. [Decisions and retained indices](construct/chord-surgery.jsonl) · [Proof replay](construct/chord-surgery-audit.json)
- The 19 walks use 25 distinct source facet shapes. Single-site additions and removals, corner replacements and end moves produced 2,886 additional facet shapes from these sources. The pair search included joins between two new shapes and joins between a new shape and an old one. No pair reached 192. The search produced 25 one-chord walks, all with the unwanted adjacency strictly inside the walk. [New forests and their specified changes](join/perturbed.json) · [Join results](join/perturbed-192-near2.json)
- Searches allowing whole stretches of the walk to move also tried changes which temporarily increased the chord count. The bounded search from the interior cases examined 700 walks and 29,431,045 interval translations. It yielded no induced path of 192 edges. [Search limits and counts](join/interior-excursions.json)
- Allowing an entire contiguous stretch in one facet to be rebuilt keeps only the rest of the walk and its original crossings fixed. Across the 25 new one-chord walks and the 19 original interior-chord walks, every such replacement gives at most 190 edges. In the larger search over 731 walks with one or two chords, 276 had no single stretch meeting all chords. Of 796 candidate replacements in the others, 600 reached an exact search conclusion and 165 had disconnected crossing sites. The remaining 31 are open. A deeper attempt stopped at the saved memory limit. [Run-by-run decisions and actual reconstructions](construct/facet-runs.json)
- Those 731 walks reduce to 650 distinct shapes. A separate full-cube search allowed up to two removals and two additions anywhere, with the visiting order free. Across 12,172,404 deletion sets no repair reached 192 edges. Trimming the ends produced 115 distinct 191-edge snakes, each identified with a bank donor by a checked cube isometry. [Finite search and its coverage](join_audit/edits.md) · [Trimmed paths and identifications](join_audit/edits-results.json)
- With just one coordinate half fixed and the other completely free, 27 more classes covering 202 labelled choices now exclude 192. Together with Round 297, 563 of the 2,358 labelled choices from the 131 donors have exact maximum 191. [Combined coverage](conclusions.json) · [Replayed SAT decisions](facets-audit.json) · [Independently replayed binary search trees](endpoint/archive-192-audit.json)

The global question remains open with reviewed project bounds $191\le a(9)\le230$. The contributor's upper bound has a saved passing audit. A fresh independent build of its full dependency chain remains outstanding. [191-edge witness](../../outputs/snake9_witness.json) · [Contributor’s audit](https://github.com/hironaka-iori/Snake-in-the-box-in-9/blob/3f1316a16c2950387cfbe82376d0d29cfe14cafb/milestones/37-230-feasibility/audit230/final-audit.txt) · [Active construction route](../../further-research/routes/ACTIVE.md)

## Manuscripts and reproduction

Theorem 37.18 and Corollary 37.19 occupy PDF pages 196–197 of the [full paper](../../paper/pdf/snake9_research.pdf#page=196). Section 51 gives the [short explanation on PDF pages 31–32](../../paper/pdf/snake9_frontier_explanation.pdf#page=31). [Build records](manuscripts.json)

The primary census can be reproduced from the repository root with the first two commands below. The next three run the independent catalogue and path checks. The final command compares the saved results from both enumerations.

~~~powershell
$guard = 'milestones/256-two-exchange-parents/run.py'
$round = 'milestones/298-facet-reconstruction'
python -B $guard "$round/join/corpus.py"
python -B $guard "$round/join/run.py" extended --target 191 --stop 192 --census
python -B $guard "$round/join_audit/verify_corpus.py"
python -B $guard "$round/join_audit/joins.py" --extended --classify-191
python -B $guard "$round/join_audit/joins.py" --extended --classify-190
python -B $guard "$round/conclusions.py"
~~~
