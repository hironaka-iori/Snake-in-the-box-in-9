# Round 295. Shortest connectors between two retained runs

Start with the marked 191-edge snake of shape 191-9. Release the first and last sixteen vertices and an interval of 80 vertices. At six of the eight placements, the 80 retained vertices form two disjoint runs. For each such placement, choose an endpoint of each run to join. A *middle* consists of both complete runs and a connecting path between the chosen endpoints. Lengths of snakes count edges. Sizes of middles count vertices.

## Which shortest connectors exist?

For each endpoint choice, remove the retained vertices other than the two joining endpoints and forbid every new vertex adjacent to a removed vertex. Compute distances to the second endpoint in the remaining cube graph. Following every edge that decreases this distance by one enumerates every shortest connector. Such a connector has no chord, since a chord would shorten it. The deleted neighbourhoods prevent chords to either run. All 24 endpoint choices admit a connection. [Catalogue, including every interior vertex in order](connectors.json) · [Enumeration](connectors.py)

The 1,190 resulting middles have 1,190 distinct shapes up to coordinate permutation, translation and reversal. They contain between 81 and 87 vertices. Exactly one is among the middle shapes supplied by the 190- and 191-edge donors in Round 294. At start 88, the shortest connections between vertices 304 and 49 have the respective intermediate vertices 48 and 305. The former occurs in the 190-edge archive. [Earlier comparison with both archives](../294-wider-free-block/README.md)

## What lengths do archived tails attain?

Align each donor independently to the retained run on its own side. At the free end use any number of consecutive donor vertices, including zero, stopping at or before the donor endpoint. A candidate tail may neither intersect nor touch the opposite run or the connector interior. The two tails must also be disjoint with no cube edge joining them. The table gives the exact maximum over all shortest connectors at each placement and all tails satisfying the indicated matching condition.

| Released interval start | Middle shapes | Whole run in a 191-edge donor | Whole run in either archive | Eight vertices at free end in either archive |
|---:|---:|---:|---:|---:|
| 28 | 35 | 161 | 164 | 178 |
| 40 | 631 | 164 | 170 | 180 |
| 52 | 29 | 163 | 164 | 178 |
| 64 | 221 | 163 | 166 | 176 |
| 76 | 112 | 168 | 175 | 180 |
| 88 | 162 | 178 | 190 | 190 |

Matching the eight vertices nearest the free end of each run still requires the whole run to survive in the finished snake. The larger bank contains 131 record donors and 1,042 labelled 190-edge donors. For each oriented match of the donor transition sequence, the search tries every assignment of unused coordinates as needed by the tail. It enumerates all surviving prefixes, chooses the longest compatible opposite prefix for each and verifies a maximum witness for every middle by checking its vertex pairs. At start 88, matching both whole runs gives maximum 190 through vertex 48 and maximum 183 through vertex 305 for the specified pair of joining endpoints. Matching just eight vertices per donor increases the maximum through 305 to 185. [191-edge archive](arms-best.json) · [Both archives](arms-mixed-best.json) · [Eight-vertex matches](arms-mixed-suffix8-best.json) · [Algorithm](arms.py)

## Free tails at the two one-vertex bridges

Fix either one-vertex bridge and a prefix of just one tail matched to either archive through its full retained run. Then allow both ends of the resulting middle to extend arbitrarily in the cube. **Every such prefix of sixteen vertices rules out 191 edges even when both tails are free beyond the retained middle.** There are 154 distinct shapes, each with an LRAT exclusion. For bridge 48 the two sides contribute 8 and 90 prefixes. For bridge 305 they contribute 4 and 52. The conclusion also holds for longer matches, with separate decisions for all 76 prefixes of length 32 and all 47 of length 56. A completion reaching 191 or more must therefore depart from every eligible donor prefix within the first sixteen vertices of any tail at least that long. [16-vertex decisions](prefix16-at191.jsonl) · [32-vertex decisions](prefix32-at191.jsonl) · [56-vertex decisions](prefix56-at191.jsonl) · [Prefix construction](prefix.py)

At length eight the catalogue contains 192 distinct prefixes. Of these, 148 exclude a completion at 191 and 44 reached their time limit. [Eight-vertex catalogue](prefix8.json) · [Decision ledger](prefix8-at191.jsonl)

Replacing vertex 48 by vertex 305 in the 190-edge donor introduces exactly one nonconsecutive adjacency, between positions 20 and 95. After dropping vertices through position 20, the interval from 21 to 190 has exact maximum 169 with both ends free. Retaining positions 21–167 or 40–167 instead gives exact maximum 185 in each case. The corresponding 185-edge witnesses are saved. Retaining 65–167 excludes 191 and 192. For a fixed contiguous middle, trimming a longer completion at its free ends realises each intervening length down to the middle itself, so exclusion at 191 also rules out all larger lengths. [Repair calculation](repair.py) · [Exact decisions and witnesses](repair.jsonl)

## What remains open with unrestricted tails?

At start 88 all four joining-end choices were also completed with only four matched vertices at each free end. Their respective maxima in the catalogue order are 167, 190, 175 and 166. For the two one-vertex bridges these maxima are 190 through vertex 48 and 185 through vertex 305. The other five placements have no complete four-vertex result in this ledger. [Four-vertex results](arms-mixed-suffix4.jsonl)

For the middle through 48, all 191-edge-or-longer completions fall into 28 cases according to the first four vertices added at endpoint 114, including the alternatives in which the tail stops earlier. The excluded case adds 122, 58 and 314 in that order and stops there. The other 27 reached their time limits. [Partition and decisions](tail-depth4.jsonl) · [Case construction](tail_partition.py)

**With each shortest middle held fixed and both tails unrestricted, 1,062 of the 1,190 middles exclude every completion of at least 192 edges.** Each exclusion has an LRAT certificate for the exact 192-edge case. Any longer completion containing the contiguous middle could be trimmed at its free ends to 192 edges. The other 128 single-middle decisions reached their time limits. Both one-vertex bridges at start 88 are among these 128. [Individual decisions and proof references](geodesic-face192.jsonl) · [Remaining shapes, joining vertices and verified lower bounds](remaining.json) · [Certificate audit procedure](audit.py)

| Released interval start | Middles excluding 192 | Middles still open |
|---:|---:|---:|
| 28 | 12 | 23 |
| 40 | 618 | 13 |
| 52 | 22 | 7 |
| 64 | 194 | 27 |
| 76 | 90 | 22 |
| 88 | 126 | 36 |
| **Total** | **1,062** | **128** |

Each placement has at least one unresolved shortest connector. Longer connectors lie outside this catalogue. Partitioning the available cube vertices into four-dimensional faces gives upper bounds from 199 to 216 edges before the exact decision. All eight middles with bound 199 have individual exclusions at 192. Grouping all shortest middles for one joining-end choice into a single decision left all 24 groups open at their time limits. [Joining-end choices and ordered connectors](connectors.json) · [Four-face bounds](geodesic-face-bounds.jsonl) · [Grouped decisions](groups.jsonl) · [Computation receipts](runs/)

The final audit independently recounted the 1,190 shortest connectors, checked the explicit constructions and replayed the LRAT certificates for all 1,495 direct exclusions in the decision ledgers. This includes all 1,062 exclusions with arbitrary tails at 192. Resource-limited runs saved decisions as they finished. A time-limited row contributes no exclusion. [Audit results](audit.json) · [Verifier](audit.py) · [Remaining connectors](remaining.json) · [Manuscript build records](manuscripts.json)

The reviewed global range is $191\le a(9)\le230$. A full independent rebuild of the contributor's upper-bound proof is pending. [Contributor theorem and saved audit](../292-rebuilding-a-free-block/contributor.json)
