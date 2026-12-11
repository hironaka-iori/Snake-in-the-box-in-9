# Moving one crossing in an eight-dimensional construction

**A single exchange of native vertices moves one crossing from 245 to 113 and allows 96-edge donor 17 to be rebuilt into Carlson’s 98-edge snake.** The native facet is given by bit 6 equal to one, numbering bits from zero. A complete 14-edge arm and a complete six-edge nonterminal return survive. The 24-edge nonterminal return retains separate sections of ten and twelve edges. The remaining four-edge native run is also preserved. [Ordered before and after paths, entry `fewest-native-edits`](constructions.json)

The old 24-edge return follows its first section through 249, then visits 121 and 113 and follows the second section to 245. Remove 121. Insert 253 between 249 and 245 and traverse the second section backwards to 113. The old and new runs have equal length. Every other native vertex stays in place. The crossing at 245 disappears and the one at 113 is added. In the opposite facet remove the eight sites

\[
2,17,35,51,135,181,182,191
\]

and add the ten sites

\[
3,49,50,59,132,133,134,149,167,183.
\]

In particular, 181 and 49 are the opposite copies of the old and new crossing sites. These two facet edits transform the source vertex set into exactly the vertex set of Carlson’s path. The induced graph determines its order up to reversal. The replay checks all 4,656 pairs of source vertices and all 4,851 pairs of result vertices, and recovers both snakes, the exchanged native site, the three retained intervals and all crossing changes. [Independent replay](replay.py) · [Results and exact native runs](replay.json)

## A rule for changing the end of a return

Let a nonterminal native run have consecutive sections ending in \(a,c,b,\ldots,t\), where \(t\) is its crossing tip and \(b\ne t\). After removing \(c\), let \(x\) be an unoccupied native vertex whose neighbours among the retained native sites are precisely \(a\) and \(t\). Insert \(x\) between those sites and reverse the section from \(b\) through \(t\). The resulting native run ends at \(b\) and has its original length. The two new adjacencies are exactly those prescribed by the condition on \(x\). All other native components are unchanged. An opposite-facet completion in which the modified run is nonterminal must vacate the mirror of \(t\) and occupy that of \(b\). In a cube, the candidates for \(x\) are the two common neighbours of \(a,t\) if those sites are at distance two. The occupancy condition eliminates candidates independently of any opposite-facet search.

If the number of native vertices is fixed, one deletion and one insertion is the smallest possible change that can alter the two crossing tips of a nonterminal component while retaining an edge of it. Indeed, for a fixed native set the component containing that edge and both its tips are determined. The donor 17 construction attains the minimum.

## Other donors and scope

For each of the eleven 96-edge and three 97-edge donors in Round 248, compare every placement against Carlson’s path. Require a main interval retained in a single run in both snakes and two other intervals of at least two edges, lying in distinct nonterminal native runs in each snake. At least one of these two returns changes its unordered pair of tips, the set of crossings changes, and the source has at least one occupied site absent in the target. Additional native runs are allowed.

| Archived donors | Longest possible retained main interval under these conditions |
|---|---:|
| 15, 16, 17, 18, 19, 901, 902 | 21 edges |
| 30, 49, 59, 69, 73, 99, 114 | 11 edges |

For the 97-edge donor 18, the 21-edge main interval is accompanied by retained sections of six and five edges. This example loses and gains three native sites and changes two crossing sites. For donor 59, the 11-edge arm is accompanied by two three-edge retained sections. This placement loses sixteen and gains fourteen native sites.

To cover every main interval of length at least eleven, match its first eleven transitions, in both target orientations. Equal source coordinates must match equal target coordinates and distinct ones must match distinct ones. Fix the crossing coordinate as well, permute the unused coordinates in every possible way, then use the first vertex to fix the translation. The resulting 502 choices of donor, isometry and crossing axis cover all possible longer intervals. For each placement, the search intersects source and target runs, considers every pair of eligible returns, and measures the longest common interval. Every listed donor attains the claimed maximum. The upper bounds refer to these fourteen donors and this target shape. [Search and hypotheses](transfer.py) · [Placements and ordered examples](constructions.json) · [Catalogue source](../../248-rooted-arm-capacity/parents.json)

An independent calculation searched at the first excluded length for each donor, using the sets of transition positions for each coordinate. It found 42 matching ordered window pairs at those lengths. Extending their coordinate assignments and comparing all three-vertex subpaths in the other nonterminal runs verified that none meets the marking and crossing conditions. Any longer retained arm would contain a window of the excluded length with the same two other returns. [Verification](exclusions.py) · [Counts by donor](exclusions.json)

## Three native changes for the 190-edge nine-dimensional example

The 190-edge seed with a 47-edge main run from Round 327 has a 34-edge and a 13-edge nonterminal return. Applying the rule in both directions to each return gives exactly three native choices. All three act on the 34-edge return at old port 129.

| Native vertex removed | Native vertex inserted | New crossing tip |
|---:|---:|---:|
| 185 | 161 | 187 |
| 152 | 145 | 156 |
| 11 | 131 | 27 |

The 47-edge arm, the full 13-edge return, and both original return lengths survive. The initial opposite facet occupies the old mirror 385 and leaves the new port mirror and the inserted vertex’s mirror empty in every case. The evidence supplies the three labelled native paths and six required crossing sites for each choice. A nine-dimensional completion requires rebuilding the opposite facet. [Nine-dimensional native choices](replay.json) · [Source 190-edge snake](../../327-releasing-a-tip-for-two-returns/nearby/matches.json)
