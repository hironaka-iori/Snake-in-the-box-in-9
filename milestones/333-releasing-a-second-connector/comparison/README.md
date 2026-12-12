# Releasing a second opposite connector

**In a seven-dimensional example, any one of the three internal connectors can be rebuilt and both ends can grow, yet 49 edges is the exact ceiling. Rebuilding two connectors gives a 50-edge path.** The analogous eight-dimensional construction proceeds from 96 to 97 and then 98. Both examples keep the complete native occupation. An internal connector is the entire opposite-facet path between consecutive visits to the native facet. Throughout the exclusions the two outer tails can change arbitrarily. The native components may occur in any order and orientation, and either global end may return to the native facet.

## Seven dimensions

Use the side with coordinate 3 equal to one, numbering bits from zero. The 49-edge parent has four native runs with lengths 5, 5, 6 and 6, all nonterminal. The three internal connectors, identified by their far endpoints, are

- $A$, from 51 to 34, along 51, 55, 53, 37, 36, 38, 34.
- $B$, from 22 to 70, along 22, 20, 84, 68, 70.
- $C$, from 87 to 114, along 87, 83, 81, 113, 112, 114.

The eight native crossing tips are 15, 59, 42, 30, 78, 95, 122 and 107. The exhibited 50-edge path keeps all eight. It preserves $A$, joins 22 to 114 along 22, 20, 84, 116, 118, 114 and joins 99 to 87 along 99, 97, 113, 81, 83, 87. The old arm ending at 107 now follows the arm ending at 30. The former third native run is traversed in reverse at the other end. The far tail from 0 through 7 stays fixed. The old far tail 99, 103 becomes 70, 66. The net far change is three sites removed, 68, 103 and 112, and four inserted, 66, 97, 116 and 118. All four native runs remain nonterminal.

| Original connectors kept | Exact maximum | Number of maximum supports |
|---|---:|---:|
| All three | 49 | 1 |
| $A,B$ | 49 | 2 |
| $A,C$ | 49 | 2 |
| $B,C$ | 49 | 1 |
| $A$ | 50 | 2 |
| $B$ | 49 | 2 |
| $C$ | 49 | 2 |

To obtain the first three two-connector exclusions, fix all native sites and the two complete opposite connectors. Any opposite vertex adjacent to a saturated fixed vertex, or adjacent to at least three fixed vertices, is unavailable. The remaining subsets have at most 15, 15 or 17 optional sites for the retained pairs $A,B$, $A,C$ or $B,C$. Enumerate every subset large enough to tie or beat the parent. A connected induced graph of maximum degree two with exactly two endpoints gives exactly one path up to reversal. This completely enumerates all qualifying paths, including those with different crossing roles or global ends. A second calculation branches on individual optional sites, updating the degree exclusions whenever it inserts a vertex. It also handles each individual retained connector in the table. [All one-release cases and ordered sequences](q7-ceiling.json) · [All seven retention choices](q7-ports.json) · [Subset enumeration](ceiling.py) · [Degree-based enumeration](ports.py)

An independent check places all twelve directed seven-dimensional optima in Palani's Tables 5.1–5.2, six shapes up to reversal, onto the prescribed native support. The resulting four distinct 50-edge supports split equally between retaining only $A$ and retaining none of $A,B,C$. The source is the same 49-edge sequence as entry 35 of the Round 272 parent bank, with entries numbered from zero. The displayed optimum is Palani row 9. [R270 source transcription](../../270-optimal-seven-dimensional-arms/README.md) · [Placed optimal paths](q7-placed-optima.json) · [Isometry replay](optimal_placements.py)

## Eight dimensions

Take native coordinate 0 equal to one. A 96-edge parent in the Round 267 bank has seven nonterminal native runs and six internal opposite connectors. The exact ceiling depends on which one is released. In every case the other five complete connectors and the seven native components are fixed. Both tails, all remaining far sites, the component order and the two global endpoints are free.

| Released far connector | 96–228 | 192–136 | 40–172 | 108–12 | 0–72 | 204–132 |
|---|---:|---:|---:|---:|---:|---:|
| Exact maximum | 97 | 96 | 96 | 96 | 96 | 96 |

The unique 97-edge completion replaces 114 by 106 inside the connector 96–228. Its far tail 178, 162, 160 then extends through 50. Keep this improved connector and release the former connector 0, 16, 80, 88, 72. The new 160–72 connector traverses 160, 162, 178, 50, 18, 82, 80, 88, 72 and site 0 becomes a one-vertex outer tail. This second step deletes 16 and inserts 18 and 82, reaching the labelled Carlson 98-edge path. The first four sites of the new connector are the entire extended tail in reverse order. Seven native runs and their crossing tips stay in place throughout. Thus a single repair from the original path can give 97 and changing a second connector is required to reach 98 from it. The two changes can be made consecutively. The six exact ceilings use the same complete subset enumeration as above and do not require a classification of the eight-dimensional optima. [Ordered 96-, 97- and 98-edge paths and counts](q8-ceiling.json) · [Source-bank alignment](q8-candidate.json)

The six-dimensional 25-edge example has three fixed native components and two internal far connectors. Keeping either one limits the length to 25 even with both tails free. Releasing both gives the recorded 26-edge optimum. [Q6 ordered paths and exact counts](q6-ceiling.json)

## Comparison with the marked nine-dimensional paths

In the Q7 example the surviving connector decides whether 50 can be attained. At the marked nine-dimensional placements 563 and 565 with native site 42, the 187-edge examples retain the original F507 connector at horizontal block 3. The Round 333 threshold decisions give the smaller ceiling of 185 with block 1 retained. The Q8 example also illustrates how a tail freed in one step can become an internal connector in the next. These comparisons concern the specified native occupations.

For every saved Q9 witness the replay verifies all unordered vertex pairs, the exact native arm and return supports, the nonterminal roles of both returns and the changes to each F507 connector. Two ordered cube paths are isometric up to reversal precisely when their transition words agree up to renaming the coordinate axes, in either direction. The starting sites then determine the translation. The replay groups all witnesses by this criterion. [Independent Q9 witness and connector checks](witness-replay.json) · [Replay](witnesses.py)
