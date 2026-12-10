# Round 323. Nonterminal returns through 91 edges of a successful arm

Consider the five 96-edge paths numbered 30, 49, 59, 69 and 73, each of which attains 191 edges as one intact arm in the nine-cube. Mark a 91-edge consecutive interval of one of them, embedded in an eight-dimensional coordinate facet. A *nonterminal return* means that, after leaving the facet containing this interval, the snake revisits that facet and then leaves it again. Path reversal and cube isometries are allowed.

## Native geometry

The five donors have 30 labelled intervals. A native vertex adjacent to an interior vertex of the interval is unavailable unless it already belongs to the interval. The additional neighbours of its ends can extend the containing run. All other native components must avoid that run and its neighbours. A component from which the path both enters and leaves the opposite facet has at least two horizontal edges. A shorter component would either repeat the crossing edge or complete a square. Every isolated native vertex uses one of the two global endpoints.

After transfer to earlier exclusions, eight intervals have no configurations remaining. The other 22 give 80 distinct surviving native occupancies up to the allowed symmetries, admitting 238 choices of crossing sites. In each, the main run has 91 or 92 edges and exactly one other component can carry the return. It has two or three edges. Of the 80 occupancies, 72 contain exactly these two components, seven contain one additional isolated vertex and one contains two. Two independent enumerations agree on every occupancy, crossing choice and interval membership. [Complete geometry](native/geometry-91.json) · [Independent enumeration of 2,272 labelled subsets](audit/native-subsets.json) · [Coverage counts](audit/agreement.json)

## Sharp thresholds for returns

At retained lengths 89 through 96, the counts of windows allowing a return are respectively 40/40, 32/35, 24/30, 12/25, 2/20, 0/15, 0/10 and 0/5. Every feasible 91-edge window first allows a return at 98 edges. Across all 110 feasible windows the universal minimum of the retained length plus seven is attained in 108. The exceptions are the 92-edge windows at offset 3 of donors 69 and 73, whose shortest paths have 100 edges. [Every shortest path and each impossible window](audit/return-existence.json)

Two nonterminal returned native components require two mutually nonadjacent three-vertex paths outside the marked interval and its neighbours. No 90-edge interval has them. At 89 edges exactly nine windows permit both returns, and all nine have explicit five-crossing witnesses. [Native obstructions and witness sequences](audit/longer-returns.json)

## Constructed snakes

The most successful reconstruction retains the first 92 edges of donor 59, makes a nonterminal return and reaches **184 edges**, five above the previous construction in this family. Its horizontal runs have lengths 92, 19, 3 and 67, with three crossings. The first and final 91-edge intervals respectively give 182 and 179 edges. The latter placement, when its main run has exactly 91 edges, cannot preserve more than 35 consecutive edges of any of the five original opposite partners in its original alignment. [184-edge witness](construct/construction-59-0-92-323.json) · [Independent witness replay](audit/witness-replay.json) · [Restrictions on preserving the opposite partner](construct/README.md)

## Passing from a fixed length to every longer snake

Orient a candidate from the main run towards its first later nonterminal native run. The intervening opposite-facet run is a snake in the eight-cube. Keep the main run, that connector, the entire returned run and the single edge leaving it. This consecutive subpath has exactly three facet crossings. If the main and returned runs have lengths $e$ and $r$, its edge length is $e+r+3+m$, where $m$ is the connector length. The eight-cube bound gives $m\leq98$. Any such subpath of at most 192 edges in a longer candidate can be extended at its two ends within the candidate to exactly 192 edges. The enlarged subpath retains the marked interval and a nonterminal return. Its complete native occupancy may change.

If the subpath already has more than 192 edges, its length is at most 196. Neither isolated native vertices nor additional arms survive this cropping. Endpoint parity and the distance parity of the two crossing sites give 177 remaining combinations of a two-component occupancy, length and endpoint colour. Their counts at 193, 194, 195 and 196 are respectively 63, 81, 26 and seven. These are the complete candidates to consider in addition to the exact-192 queries. [All minimal spans](native/minimal-candidates.json) · [Independent orientation and parity derivation](audit/minimal_spans.py)

The exact-192 calculation closes 19 of the 30 windows. Adding the longer-span decisions closes 18 windows for **every length of at least 192**, including donor 59's final interval. That interval required six exact-192 refutations and eight longer-span refutations. Across the census 94 exact-192 LRAT certificates and 38 longer-span LRAT certificates were replayed. Four fixed-length colour cases also fail by parity. The coverage records distinguish each proved case from timed-out and unattempted cases. [Exact-192 coverage](native/coverage-192.json) · [All-length coverage](audit/coverage.json)

The unrestricted lower bound is provided by an explicit 191-edge path. The contributor’s unconditional theorem gives an upper bound of 230. Its published certificate-interface audit was inspected at its current revision. [Current theorem and build scope](audit/contributor.md)
