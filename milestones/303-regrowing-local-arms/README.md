# Rebuilding both ends around a locally reconstructed middle

**Every 150-edge segment of a 192-edge snake in the nine-cube must contain a 15-edge segment absent from all 131 archived 191-edge snakes.** Each local comparison permits any cube isometry and either orientation. The result also holds for any 191-edge shape outside the archive.

Equivalently, take any 150-edge induced path whose 136 consecutive 15-edge segments each occur somewhere among the donors. Extend its two ends by any induced tails in the whole cube. The maximum over all such constructions is 191, and the maximisers are precisely the 131 archived shapes. The 136 short segments may come from different donors. The lengths, directions and visiting order of both tails are free. [Complete search](k15-middle150-left192-budget1300000000.json) · [Enumeration and path verification](regrow.py) · [Free tail construction](Tail.cs)

## Proof by finite enumeration

Start with a recognised local segment. Extend it by one coordinate at a time, requiring that each new 15-edge segment agrees with an archived segment after renaming coordinates by first appearance. Previously used coordinates which do not occur in the latest segment are tried individually. All entirely unused coordinates are represented by the first unused one. Reject any repeated vertex or any site adjacent to a previous vertex other than the current tip. The full enumeration gives 752,188 directed 150-edge middles up to translation and coordinate permutation. Identifying reversal leaves 376,094 shapes. [Donor language and independent counts](../300-recutting-188/arms/README.md)

For each representative, first choose a left tail in its actual cube coordinates. At every attainable left length, hold that tail fixed and grow every permissible right tail, stopping at 192. A new site must be unoccupied and have exactly one occupied neighbour, its current tip. Thus every generated path is induced. Conversely, each candidate embedding can be put in the coordinates of one stored middle and its left and right tails added in that order. This enumerates every split of the added edges. The census examined 1,040,499,497 paths with a marked middle and recovered the 131 archived 191-edge shapes. None reached 192. Any longer path containing such a middle has a 192-edge subpath containing it.

| Middle length | Directed middles | Shapes up to reversal | Free-end placements examined | Shapes at 191 | Paths at 192 |
|---:|---:|---:|---:|---:|---:|
| [176](k15-middle176-left192-budget180000000.json) | 30,450 | 15,225 | 401,858 | 131 | 0 |
| [166](k15-middle166-left192-budget240000000.json) | 137,010 | 68,505 | 7,460,902 | 131 | 0 |
| [154](k15-middle154-left192-budget550000000.json) | 499,536 | 249,768 | 265,241,732 | 131 | 0 |
| [150](k15-middle150-left192-budget1300000000.json) | 752,188 | 376,094 | 1,040,499,497 | 131 | 0 |

The placement counts include the successive path lengths as well as every left/right allocation. A path can have several marked middles. Two additional searches centred a 142- or 132-edge middle and reached their computation limits. They give no exclusion for the remaining middles. [142-edge search](k15-middle142-left192-budget450000000-centred.json) · [132-edge search](k15-middle132-left192-budget450000000-centred.json)

A second enumeration reconstructed the 752,188 directed middles from first-use transition labels, then grew a pair of tails by extending both sides alternately before completing the longer side. It independently recovered exactly 5,502 marked placements at 191 edges and none at 192. Its counts agree with the first calculation for each allocation at 190, 191 and 192 edges. A duplicate launch of the replay was stopped. The recorded complete decision comes from the original process. [Independent calculation and split counts](audit/k15-middle150-0-875.json) · [Proof of coverage](audit/README.md)

## Consequences for location

The central 150 edges begin after 21 steps of a 192-edge snake. They contain a missing 15-edge segment. Extend that segment by a total of 21 steps, assigning any number from zero through 21 to its left. These 22 intervals exist in the path and have consecutive starting positions. Each is a missing 36-edge segment, since any donor containing one of them would also contain the original 15-edge segment.

There is also a bound on how many positions can match, with no requirement of consecutive starts. For a window length $m$ between 15 and 150, a 192-edge snake has at least $\min(m-14,43)$ missing $m$-edge windows. Mark every start at which the 15-edge window occurs in the archive. Each uninterrupted run of marked starts has length at most 135, since 136 consecutive marks would give an excluded 150-edge segment. A run of length $g$ can supply at most $\max(0,g-(m-15))$ recognised $m$-edge starts. If at most one run supplies any, the 135 bound leaves at least 43 missing starts. If at least two runs contribute, at least one 15-edge start is missing and at least $2(m-15)$ marked starts are lost in passing to length $m$. This leaves at least $m-14$ missing starts. These counts apply to positions and permit repeated shapes.
