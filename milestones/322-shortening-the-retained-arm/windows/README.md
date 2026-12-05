# Shortening the five successful 96-edge arms

The donors are the five eight-dimensional paths numbered 30, 49, 59, 69 and 73 in Round 248. Offset zero starts at the first vertex in that catalogue. A window of length $m$ has $m$ edges and $m+1$ vertices. Its containing path may extend at both ends and use any of the nine coordinates. All results are invariant under cube isometries and reversal.

## Removing one edge

**Theorem.** For each of the two 95-edge windows of each of the five donors, the longest snake in the nine-dimensional cube containing that window has exactly 191 edges.

| Donor | 191-edge witness in the archive | First 95 edges | Last 95 edges |
|---|---:|---|---|
| 30 | 0 | Full-cube refutations for both endpoint colours | Full-cube refutations for both endpoint colours |
| 49 | 3 | Full-cube refutations for both endpoint colours | Full-cube refutations for both endpoint colours |
| 59 | 4 | Native-facet enumeration and both endpoint colours | Native-facet enumeration and both endpoint colours |
| 69 | 5 | Contains the excluded 91-edge interval of Round 284 | An excluded 95-edge interval of Round 282 |
| 73 | 8 | Contains the same 91-edge interval | Isometric to the final 95 edges of donor 69 |

Each witness contains the entire corresponding 96-edge donor and hence every shorter window considered here. The vertex sequences are in the [191-edge archive](../../../work/bank9.json). The [attainment ledger](../../321-rejoining-a-severed-arm/successful-96-audit.json) identifies the occurrences. The direct calculation removes impossible completions of the specified interval using previously proved bounds. For both windows of donor 59, an extension of the core within its original facet recreates the entire 96-edge donor. The remaining case has precisely the given window occupied in that facet. The calculation allows every opposite-facet site consistent with an induced path.

To pass from the decision at 192 to an upper bound, suppose the full path has $L\ge192$ edges and its prescribed $m$-edge window begins at offset $i$. Begin a 192-edge subpath at $\min(i,L-192)$. It ends at or after $i+m$ whenever $m\le192$. This subpath retains the entire prescribed interval and has the same induced-path property. Ruling out 192 edges therefore rules out every larger length for that interval.

## Removing two edges

**Theorem.** All 15 labelled 94-edge windows have exact maximum 191 in the nine-cube. There are 13 distinct shapes at this length up to isometry and reversal. At length 95, the ten labelled windows give nine distinct shapes.

The three possible offsets remove the last two edges, one edge from each end, or the first two edges. The table gives the number of native occupancies requiring a parity decision once inherited impossibilities have been removed. A zero means that the window already contains a previously excluded shape.

| Donor | Offset 0 | Offset 1 | Offset 2 | Attaining 191-edge record |
|---|---:|---:|---:|---:|
| 30 | 2 | 1 | 2 | 0 |
| 49 | 4 | 1 | 2 | 3 |
| 59 | 4 | 1 | 2 | 4 |
| 69 | 0 | 0 | 0 | 5 |
| 73 | 0 | 0 | 0 | 8 |

Every 94-edge window of donors 69 and 73 contains the same 91-edge shape from Round 284. For the other nine windows, the non-inherited native occupancies in the table each have both endpoint colours excluded by geometric incompatibility or a checked refutation. Every attaining record contains the full donor starting at offset zero. The deduction from 192 edges to all longer lengths is the same as above.

## When can an arm return to its original facet and leave again?

**At 192 edges, retaining any 93 consecutive edges of any of the five donors prevents a return followed by another departure.** A tail that returns to the original facet must finish there after at most one horizontal edge.

Every returned native site must be at distance at least two from the retained interval, since an edge joining distinct native runs would be a chord. For a return followed by departure, the two crossed native endpoints cannot coincide, and they cannot be adjacent since their opposite copies would complete a four-cycle. Their native run must therefore contain a three-vertex path. Among the 20 labelled 93-edge windows, only the last 93 edges of donors 69 and 73 admit such a path in their sets of non-neighbours. These sets are respectively $\{0,8,12\}$ and $\{0,4,12\}$. Both windows contain the [excluded 91-edge interval of Round 284](../../284-unrestricted-93-edge-middle/README.md). In all other cases the non-neighbours induce isolated sites and disjoint edges. Consequently a 192-edge candidate with a nonterminal return can retain at most 92 consecutive edges of one of these donors. [The 20 hole graphs and exclusion offsets](return-threshold.json) · [Return packing argument](../audit/README.md)

## Native-facet enumeration

Place the window in the facet with ninth coordinate zero. Extend its first and last edges within that facet in every possible way, allowing either tip to stop at any stage. This lists all possibilities for the connected component containing the window in the induced graph on occupied sites of the original facet. Every other occupied site of that facet must have distance at least two from this component. Enumerate subsets of these sites, discard cycles and degrees greater than two, then identify configurations related by an isometry or reversal. Other components may have any size. An isolated native site must meet its unique vertical neighbour and is a global endpoint. Thus, at 192 edges, at most two isolated native sites may occur and their parities must agree. In addition, every nontrivial native component must cross to the opposite facet from one of its two ends, since the target contains opposite-facet sites.

For each remaining native occupancy and each endpoint colour, select the sites of the opposite facet. Impose the two exact parity populations, the induced degrees and the known capacities of small cube faces. A solution decomposes into a path with two endpoints and, potentially, disjoint cycles. Any such cycle yields a valid clause excluding complete occupancy of its vertices in subsequent solutions. A connected 193-site solution provides a candidate construction. A refutation is trimmed and replayed to the empty clause. A time limit leaves the case open.

The [full-cube decisions](decisions.json), [native occupancies and individual decisions](facet-cases.json) and [window-to-case ledger](facet-windows.json) retain the exact scope of every case. [Coverage](coverage.json) gives individual offsets, attaining donors, dependencies and reconstructed mask counts. The source of the exact CNFs and inclusion arguments is in [windows.py](windows.py), [facets.py](facets.py) and [coverage.py](coverage.py).

## Equality for the full 96-edge arms

**Theorem.** Every induced 191-edge path in the nine-cube containing one of the five intact 96-edge arms has that arm at an endpoint. For a fixed labelled arm the five attaining paths are exactly its five recorded one-crossing constructions. Across the five arm shapes there are precisely 25 attaining shapes up to cube isometry and reversal.

| Arm | Attaining records in the 191-edge archive |
|---|---|
| 30 | 0, 1, 2, 7, 20 |
| 49 | 3, 12, 14, 19, 23 |
| 59 | 4, 13, 15, 18, 24 |
| 69 | 5, 6, 10, 16, 21 |
| 73 | 8, 9, 11, 17, 22 |

For each donor, its sites and their neighbours cover its native facet, and neither tip can extend within that facet. Thus an internal occurrence would cross from both tips to the other facet. All other occupied sites must then be in the opposite facet. The calculation permits both global endpoints to occupy any legal sites in that facet, including a crossing site, and imposes the 96 sites of each parity required at 191 edges. All placements of the 131 archived 191-edge paths containing the given labelled arm are listed. For each donor there are five and they all put its first or last vertex at a global endpoint. Blocking those five terminal placements cannot remove an internal example. In each of the five cases the resulting formula has a checked refutation. Hence an internal occurrence is impossible. [Five interior refutations, replay receipts and aligned archive placements](equality.json) · [Geometric reduction and complete terminal classification](../../248-rooted-arm-capacity/README.md)

**Forced completion.** For donors 49 and 69, every 191-edge path containing the first 95 edges also contains the missing final edge of that particular donor. In either case the classification in the table already follows from those first 95 edges.

In the original facet, the only possible occupied sets are the sites of the 95-edge prefix itself and those of the entire donor. A search fixing the first of these sets permits one or both native endpoints to cross, with either global endpoint free. Blocking the known archive gives a refutation for each prefix. None of the archived placements through either prefix has this smaller native occupancy. The full donor must therefore be restored. An independent enumeration recovers every admissible site of the native facet and every labelled archive placement. [Complete native and archive census](attainment.json) · [Independent formula and trace audit](../audit/equality-audit.json)

## Reconnecting a 92-edge prefix through the opposite facet

Donor 30 ends with the sites $63,55,53,52,48$. Its first 92 edges end at 63. The only native sites at distance at least two from the retained prefix are $48,52,53$. A nonterminal return must therefore traverse the entire path $53,52,48$ in either direction, entering and leaving through the opposite copies of its ends. Fixing this occupancy preserves every original donor site except 55. One direct reconstruction replaces the two edges $63,55,53$ by a detour through the opposite copies of $63,55,53$ or of $63,61,53$. The opposite arm may then be rebuilt.

The [construction search](return_grafts.py) embeds intervals of recorded eight-cube paths at the free ends of such joined paths and allows either end to grow further. The [unrestricted opposite-facet calculation](return_search.py) permits any bridge length, both orientations of the bridge and free global endpoints. At target 192 the [independent native enumeration](../audit/native-return-families.json) extends the calculation to 15 possible native occupancies across the ten surviving 92-edge end windows. For each occupancy the [target calculation](return_census.py) forces both crossings of the returned component and allows the first, last or both ends of the long native component to cross. Each endpoint-colour decision covers all compatible choices of these crossings.

For donor 30's 92-edge prefix, both possible endpoint colours at 192 were excluded. Every possible genuine return for this prefix requires the same native occupancy and both crossings of $53,52,48$. The result therefore covers every bridge in the opposite facet for this prefix at the specified target length. [Both refutations and all cycle cuts](genuine-return.json) · [Independent reproduction](../audit/first-return-audit.json)

**Construction.** An explicit path of 171 edges retains donor 30's full 92-edge prefix and makes a genuine return. Starting in the original facet, its four successive runs have 92, 4, 2 and 70 edges. Three crossings give $92+4+2+70+3=171$. The two-edge native return is $53,52,48$. The first opposite-facet bridge joins the copies of 63 and 53, and the final opposite-facet arm starts at the copy of 48. All 172 sites are distinct, and the Hamming-distance-one pairs are precisely the 171 consecutive pairs. The same specified family has a refutation at exactly 191 edges. [The 172 vertices](return-construction.json) · [Proof at 191](genuine-return.json)

**Theorem.** A 192-edge snake retaining any 92 consecutive edges of any of the five donors cannot return to the original facet and subsequently leave it. A construction of that length with such a return requires releasing at least five donor edges. Any longer retained interval contains a 92-edge window, and the same nonterminal return remains present relative to that window.

Of the 25 labelled windows, 13 have no qualifying native geometry at target 192, and two contain an interval already excluded at that length. The ten survivors give 15 isometry classes of native occupancy. Both endpoint colours were refuted for every class. These 30 decisions cover all 45 choices of crossing sites up to isometry and all 60 compatible combinations of crossing sites and endpoint colour. The last case to close was the final 92 edges of donor 59 with even global endpoints. Each refutation was replayed to the empty clause. [Coverage by window and native mask](return-coverage.json) · [All decisions and cycle cuts](return-census.json) · [Independent reconstruction](../audit/return-census-audit.json)

## Search for additional 191-edge constructions

Fix a labelled window in its facet. To list archived paths through it, align the window against every position and both orientations of each of the 131 archived paths. All eight coordinates of the window occur. The images of those eight coordinates therefore determine the image of the remaining coordinate, and the image of the initial vertex determines the translation. This enumerates every placed archived path containing the window. Equal site sets represent the same undirected path because occupancy induces the path.

At 191 edges the two parities contain 96 sites each, with one endpoint of either colour. The [equality search](equality.py) excludes each archived placement by a single clause. Its optional additional bound uses [Round 311](../../311-changing-a-parity-class/parity/README.md). A path outside the archive can share at most 93 sites on either parity with any archived placement. An unrestricted connected model is checked against the full archive and examined for a legal 192nd edge at either end. Each [decision](equality.json) records the exact placement count, whether the parity bound was used, and the outcome.
