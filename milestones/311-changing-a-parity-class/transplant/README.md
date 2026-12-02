## The exact donor overlap increases from 148 to 159

For the same saturated five-face of type $7,7,1,1$, the largest number of consecutive donor edges that can survive in an actual connected snake depends on the chosen donor catalogue. For the 131 archived 191-edge donors it is exactly 148. For **all 1,042 archived 190-edge donors it is exactly 159**. The extremal interval of 190-edge donor 522, between vertex indices 11 and 170, occurs in a verified 184-edge snake containing the complete prescribed face.

All 1,042 donors were checked against every coordinate placement and all 960 labelled patterns of the face. Only donors 522 and 524 allowed even a disconnected linear-forest union with a 159-edge interval, and none allowed a longer interval. The exhibited 184-edge snake supplies the matching lower bound for a connected union. [Complete reconciliation and 184-edge witness](190-overlap.json) · [Sharp 148-edge bound for the 191-edge donors](../../310-recombining-missing-face-snakes/transplant/overlap/connected-overlap.json)

The construction searches made a selection among the compatible source intervals and bounded the number of states in some two-ended searches. Their maxima for the lengths of whole snakes give attained lower bounds. The compatibility census underlying the 159-edge upper bound is exhaustive. [Final 562-donor census](near190-480-1042-95.json) · [Constructions from these sources](near190-480-1042-95-grow-220000.json)

## Filling the missing vertex in sixteen 189-edge donors

Sixteen catalogued 189-edge paths can be placed so that their marked five-face contains exactly fifteen of the required sixteen vertices. In the common coordinates, all lack vertex 9. Keeping a prefix and a suffix of at least eight edges each, delete one consecutive block of 1–40 donor vertices. Restore every prescribed face vertex, reconnect the mandatory components in any order, and allow arbitrary growth at the two ends. **The exact maximum in this family is 187 edges.** From 97,600 possible gap placements, 8,448 gave linear forests. Their 6,149 inequivalent configurations were all exhausted. The 16 shapes found at 187 coincide with the preceding round's catalogue.

Removing 41–65 vertices also produced these sixteen 187s. Of 9,142 inequivalent configurations, 7,574 were exhausted and 1,568 reached the search limit. The wider computation gives an attained lower bound of 187. [Complete 1–40 census](gaps-1-40-trim0-cap400000.json) · [Wider gap search](gaps-41-65-trim0-cap180000.json) · [Source indices and full geometry](repair.py)

### Necessary scattered deletions

Choose the direction of each of the sixteen donors so that the three neighbours of vertex 9 occur at donor indices $i,i+2,i+10$, in that order. At $i$ lies face vertex 13, preceded by the required face vertex 15. The two exterior neighbours of 9 are 41 and 73 in either order. Since both 15 and 9 must be adjacent to 13 in the final snake, the old vertex at $i+1$ must be omitted. At least one of the old vertices at $i+2,i+10$ must also be omitted because 9 can have degree at most two. If only two old vertices are omitted, deleting $i+2$ would leave the old vertex at $i+10$ with three neighbours. Thus the unique possible pair of omissions is $i+1,i+10$.

More generally, adding one vertex to an induced path with some old vertices removed creates a forest of paths exactly when the added vertex has at most two surviving neighbours, each of these has at most one surviving old neighbour, and two surviving neighbours belong to different old intervals. The first two conditions are precisely the degree bounds. The last rules out the only possible cycle, as the old intervals are individually induced paths. The scattered deletion census enumerates all deletion sets satisfying these conditions and reconnects their components in every order and orientation. [Enumeration and construction](deletions.py)

**Sharp four-omission theorem.** For each of the sixteen specified 189-edge donors $P$ in its recorded placement, let $F$ denote the prescribed set of sixteen vertices. Among all induced paths $S$ of any length in $Q_9$ containing $F$, the minimum of $|V(P)\setminus V(S)|$ is exactly four.

For the lower bound, deletion of exactly two old vertices permits one forest per donor and deletion of exactly three permits 175 per donor. Across all sixteen donors, exhaustive reconnection of the 16 and 2,782 inequivalent configurations, respectively, yielded no connected completion at any length. The local degree obstruction rules out zero and one omission. [Two omissions](delete-2-cap1000000.json) · [Three omissions](delete-3-cap1000000.json)

For attainment, orient each donor so that its central segment starts with $15,13$. For fourteen of the donors, replace the subpath

$$
(13,45,41,40,32,36,4,68,76,72,73,65)
\quad\longrightarrow\quad
(13,9,41,40,32,36,4,68,64,65).
$$

The other two donors use the same replacement with coordinate bits 32 and 64 interchanged. Each replacement deletes four vertices, adds two, and leaves the two ends of the subpath fixed. The resulting 187-edge path meets the marked five-face in exactly $F$ and has been checked for every adjacency and chord on each of the sixteen full donor paths. For donor 0, the replacement deletes vertices 45, 72, 73 and 76 at indices 133, 140, 141 and 142 and inserts vertices 9 and 64. Of its 15,219 admissible four-deletion sets, only this one has any connected completion, and 187 is its exact maximum. [Full vertex sequences](four-omissions.json) · [Construction](four.py) · [Donor 0 four-omission census](delete-4-donors0-1-cap1000000.json)

The other fifteen four-deletion uniqueness censuses remain open. Two further planned runs concern independently placed arms of the sixteen near misses and a second formulation of the 65-vertex gap problem. Their scripts have been retained for resumption. [Arm exchange](exchange.py) · [Vertex-set formulation](complete_gap.py)
