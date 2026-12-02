# When can an arm leave the 168-edge reconstruction family?

**Any 192-edge snake must differ from every archived 191-edge donor on at least five coordinate axes.** More precisely, delete any one step of the proposed 192-edge path and align the 191 remaining transition labels with any of the 131 donors under any coordinate relabelling and either orientation. At least three aligned positions must disagree. Across the unequal pairs, at least five distinct coordinate labels must occur. Exhaustive four-coordinate reconstruction resolved all 19,014,912 possible projected insertions. It also ruled out opening the published 192-edge coil while following a full turn of its trace on five coordinates. [Theorems and computations](insertions/README.md)

## Sharp thresholds for leaving the previous family

Round 306 grouped together 4,925 long snakes by repeatedly rebuilding a 168-edge interval from its projection onto six coordinates and growing both ends. Round 307 determines exactly how much of a donor can survive the first move outside that family. An interval is consecutive, and the retained positions occur in order, including steps that disappear in projection. Cube symmetries and reversal are allowed.

| Retained coordinates in the nine-cube | Longest retained interval allowing escape | Outside 189-edge shapes at that length |
|---:|---:|---:|
| 9 or 8 | 165 edges | 4 |
| 7 or 6 | 167 edges | 2 |

The source catalogue contains 3,752 shapes of length 189. The search allows arbitrary changes outside the interval and asks for an outside path of at least 189 edges. Every longer output containing the retained interval would have a 192-edge subpath containing it if it reached 192. Retaining eight coordinates determines the ninth up to translation, since every step that disappears must use that single omitted axis. With two omitted axes, the choice of which one to use can change.

## The two extremal constructions

Both use the same donor. After aligning its coordinates, copy the first 165 edges, change edge 166 from coordinate 0 to coordinate 3, then copy edge 167 on coordinate 5. Append one of two explicit 22-edge tails. The resulting paths have 189 edges and agree on their first 178. Their remaining 11-edge tails differ by interchanging coordinates 2 and 3 about the common vertex. A direct check verifies 190 distinct vertices and precisely 189 adjacent pairs in each path. The two complete paths are inequivalent under cube symmetry and reversal. [Vertex lists and both tails](threshold/167/construction.json)

Exhausting all 7,252,728 donor intervals and coordinate triples, including the two additional donors in the next generation, gives a closed catalogue of 3,754 shapes at 189 edges, 1,042 at 190 and 131 at 191. The terminal two rows of the table above have different counts because they optimise different lengths. The four literal outputs are one-move results at length 165. [Construction, closure proof and literal comparisons](threshold/README.md)

## A criterion for rebuilding four omitted coordinates

Fix five visible coordinates of a prospective nine-dimensional path. All visits at one visible vertex must be placed in a single four-cube. Consecutive visits in the original path must be joined if they occur at that vertex. Every other pair there must be distinct and non-adjacent. This gives a prescribed bipartite graph, with the two sides determined by parity.

For any bipartite graph with specified non-empty sides, let $M$ be the binary adjacency matrix between its sides. Choose a reference row and column, numbered zero, and write

$$
D_{ij}=M_{ij}+M_{i0}+M_{0j}+M_{00}\pmod 2.
$$

Let $r$ be the binary rank of $D$, and let $R,C$ be the greatest multiplicities of an identical row and column in $M$, respectively. The prescribed graph admits a parity-preserving induced embedding in $Q_4$ **if and only if**

$$
r+\lceil\log_2 R\rceil+\lceil\log_2 C\rceil\le 2.
$$

When one side is empty, the opposite side may have at most eight vertices. When $r=2$ and the embedding exists, every labelled placement is equivalent under a unique parity-preserving symmetry of the four-cube. A construction can then fix one placement of all visits to this fibre. Adjacencies and equalities between neighbouring fibres still have to be enforced. The criterion agreed with direct placement on all 65,536 labelled four-by-four matrices, of which 13,386 embed. [Written proof](../../paper/snake9_research.tex) · [Independent finite comparison](fibres/spectrum.json)

For example, suppose a candidate visits a fibre five times, twice on one parity side and three times on the other, with all five visits separated in the path. The required matrix is the zero matrix with two rows and three columns. The left-hand side is $0+1+2=3$, so this pattern is impossible even though only five of the sixteen vertices were requested.

Any snake meets any four-dimensional coordinate fibre in at most eight vertices, including visits made in separate runs. Thus **the 193 vertices of a 192-edge snake must project to at least 25 of the 32 visible vertices for every choice of five coordinates**. This restriction applies to every candidate, including those unrelated to the archive.

## Construction searches

The four-coordinate search redraws each retained interval in all four hidden coordinates before growing both exterior arms. Applied to the seven Round 306 escape paths, every 158-edge interval and every choice of four omitted axes was exhausted. The search recovered 32 archived 191-edge shapes. Its maximum is exactly 191 on this family. Four further explicit 189-edge constructions show why changing a fourth coordinate matters. For each, the longest projection shared with any of the seven donors rises from exactly 144 edges with three omitted axes to exactly 151 with four. In eight dimensions, donor 30 and Carlson's 98-edge path give the analogous increase from 18 to 25. [Direct alignments and vertex sequences](four/README.md)

The verified global lower bound remains 191 edges. The contributor's upper bound is 230 with an independent rebuild of its full dependency chain pending. The archive restrictions are computer-assisted finite proofs. The fibre criterion, its rigidity corollary and the eight-vertex capacity bound have written proofs. [Witness and upper-bound reference](../../README.md) · [Machine-readable round record](checkpoint.json)
