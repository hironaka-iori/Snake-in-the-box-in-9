# Rebuilding both parities of an inherited path

## Two choices at each position

Let $P=(v_0,\ldots,v_m)$ be a labelled induced path in a simple graph. Give each position $i$ an optional alternative $w_i$. Some positions may be fixed. A choice of the alternatives represents a set $F$ of changed positions. Two chosen vertices must be distinct. They must be adjacent precisely when their positions are consecutive.

**Theorem.** There is a directed graph of implications between changed positions, together with a list of forbidden pairs of changes, which describes all the feasible sets $F$ exactly. A feasible set is closed under the implications and contains no forbidden pair. A repeated member in a forbidden pair represents an individually impossible change.

For each $i<j$ discard any pair of values which violates the preceding conditions. The original pair $(v_i,v_j)$ always satisfies them. If $(w_i,v_j)$ fails, changing $i$ requires changing $j$; if $j$ is fixed, changing $i$ is forbidden. The analogous rule applies when $(v_i,w_j)$ fails. If $(w_i,w_j)$ fails, forbid changing both $i$ and $j$. Every listed implication or conflict is necessary. Conversely, a violation in a proposed path occurs at a pair of positions and is recorded by the corresponding rule. This proves the condition for arbitrary choices of the $w_i$.

Consider an additional requirement that forbids specified values at individual core positions. Write $A$ for its set of forced changes, and $B$ for the set of changes it forbids. Both sets may contain the same position. The least possible change set is the set $C(A)$ of positions reachable from $A$ by zero or more implications. A solution exists precisely when $C(A)$ is disjoint from $B$ and contains no forbidden pair. When these conditions hold, taking exactly $C(A)$ gives an explicit path.

**Pairwise criterion for exterior vertices.** Suppose prescribed exterior vertices already meet the distinctness and adjacency conditions amongst themselves, and their intended adjacencies to core positions are specified. They can all coexist with a single choice of the core if and only if every one or two can coexist with some choice. For a subset of exterior vertices, their adjacencies to each core position always retain the designation from the full path. Omitting a vertex during the pairwise decision therefore does not create a new required edge.

Indeed, each exterior vertex forbids a collection of original or alternative values. The least simultaneous set of changes is the union of the individual reachability closures. If a forbidden change is forced, a single exterior vertex forces it and one forbids it. If a forbidden pair is forced, each of its two members is forced by a single exterior vertex. Either failure already occurs with at most two exterior vertices. This proof gives the entire compatible core at once. No assumption requires a bound on the number of changes or that they all belong to one cube parity.

The general logical mechanism is the implication description of clauses with at most two literals. The original path gives a satisfying assignment in which every change variable is false. The geometric reduction also applies when each position is merely given two options with no known valid path. Solve its binary clauses first. If there is a solution, make it the reference path and then use the preceding pairwise criterion. [Aspvall, Plass and Tarjan, *A linear-time algorithm for testing the truth of certain quantified Boolean formulas* (1979)](https://doi.org/10.1016/0020-0190(79)90002-4)

An elementary majority construction also follows directly from the pairwise definition of a path. Give same-length partial drawings positive weights. Every two occupied positions in a drawing satisfy the prescribed equality and adjacency constraints. If each position has some vertex of total weight strictly greater than half the weight of all drawings, taking these vertices gives a complete induced path. The drawings supporting two specified majorities intersect. Their common drawing certifies this pair of chosen positions. With three equally weighted drawings, it suffices that two agree at each position. No input drawing need be complete.

## Recombining two inherited paths

**Two-parent reconstruction.** Place two valid snakes $P=(p_i)$ and $Q=(q_i)$ with the same number of edges in the same labelled graph. At each index choose the vertex supplied by either parent. Give a directed arc $i\to j$ whenever taking $q_i$ together with $p_j$ violates the required distinctness or adjacency between the two indices. Then every feasible reconstruction is obtained by taking the positions of $Q$ in a set closed under all these arcs and taking the positions of $P$ elsewhere.

Both parents already realise every required pair internally. Consequently no pair of changes is forbidden and the displayed arcs are the only restrictions. All vertices of each strongly connected component must be chosen together. Order the components by reverse reachability; then the feasible change sets are exactly the order ideals of this partially ordered set. Thus the family of binary selections is closed under union and intersection. If $p_i=q_i$, either selection represents the same cube vertex; counting different geometric paths can instead fix that choice in advance. The polarities of the two parents may be exchanged, and both paths may first receive independent cube isometries.

Prescribed exterior edges supply lower and upper restrictions on the ideal. Take the closure of every position forced to choose $Q$. It gives a reconstruction precisely when none of the resulting positions is forced to choose $P$. This permits arbitrarily many switches in an ordered combination of the two parents. Occurrences of the same cube vertex at different indices and chords between distant pieces are all enforced by the arcs.

## Changes across coordinate squares

For a cube path put $w_i=v_{i-1}\mathbin{\oplus}v_i\mathbin{\oplus}v_{i+1}$ at every interior position. Here $\oplus$ is coordinatewise addition modulo two. The two transition axes at $i$ are distinct, so $w_i$ is the other common neighbour of $v_{i-1}$ and $v_{i+1}$. Altering $i$ exchanges these two axes in the transition word.

In an induced path, every three consecutive transitions have distinct axes. Consecutive equal axes would repeat a vertex; a triple of the form $a,b,a$ would introduce a chord. Changing two adjacent interior positions moves their two assigned vertices to Hamming distance three. Thus admissible simultaneous changes are exactly the disjoint adjacent swaps of transitions whose resulting path is induced. An individually invalid change can still force other changes at distant positions. The reachability rule handles this case directly.

Fix a donor interval and its two tips. At every interior position allow the original cube vertex and its opposite corner. The outer ends can now be rebuilt freely with any specified total length. For each new exterior vertex, the search checks adjacency to the two original tips, whether its interior requirements are individually compatible, and whether they can coexist with each previous exterior vertex. Ordinary cube distances amongst the exterior vertices check their own intended path order. The pairwise criterion shows that these decisions are sufficient. Growing the left tail first and the right tail second covers every distribution of the remaining edges. The least set of changes then supplies an explicit full sequence. [Corner implications and free growth](Corner.cs) · [Independent witness and provenance verification](corner.py)

Round 291 kept selected positions on a coordinate projection and allowed selected gaps to gain two edges. Here the retained object is an interval in the full cube, its length is fixed, and both parities can change simultaneously while free outer edges are added. The earlier fixed-parity Hamiltonian criterion also permits the order and all choices on the other parity to vary. [Projected detours](../../291-simultaneous-projected-detours/README.md) · [Parity contraction](../../232-minority-contraction/MATHEMATICAL_NOTE.md)

## Four-dimensional example requiring two changes

Start with the six-edge snake $(0,1,5,7,15,14,12)$ in $Q_4$, with vertices written as binary integers. To append 13, the vertices 5 and 15 at positions 2 and 4 must both change, since each is adjacent to 13. Their opposite corners are 3 and 6. The resulting seven-edge snake is

$$
(0,1,3,7,6,14,12,13).
$$

Thus even a single outer edge can require simultaneous changes at several core sites. All 32 possible corner assignments were checked by counting differing bits for each of the 28 pairs of final positions. This assignment is the unique solution. [Exact four-dimensional witness](four-dimensional-example.json)

## Shortening a simultaneous corner change

Let an $L$-edge interval be obtained from an ordered donor interval by a single set of simultaneous square-corner changes with fixed endpoints. If $0<k\le L$ and $L-k$ is even, it contains a $k$-edge interval obtained in the same way, again with both donor endpoints fixed. To prove this, write $L-k=2h$. The $2h+1$ possible starting positions contain at most $h$ changed vertices: the very first position is fixed and adjacent changes are impossible. The $2h+1$ possible final positions also contain at most $h$ changes, since the last position is fixed. Some choice therefore has neither endpoint changed. Each interior vertex still has its own original two neighbours in the reference interval, so it retains the prescribed two choices.

In particular, if the two consecutive lengths $k$ and $k+1$ are excluded for every interval of a donor archive, all larger such intervals are excluded too. The parity hypothesis on a single prescribed length can matter. Swapping the first and last pair of transitions in a four-edge geodesic changes positions 1 and 3. Neither length-three subinterval then has both original endpoints.

## The longest such interval in a prospective 192-edge snake

**In any 192-edge snake, a contiguous interval obtained from one of the 1,173 archived 190- and 191-edge donors by one simultaneous layer of square-corner changes has at most 179 edges.** The source interval can occur at any offset. Its two endpoints are kept and any number of internal positions of either parity may change. The donor may be translated, relabelled or reversed. Both exterior tails, their lengths and their cube vertices are free.

| Donor length | Retained edges | Labelled intervals | Exterior edges | Growth visits | Unresolved | Length 192 |
|---:|---:|---:|---:|---:|---:|---:|
| 190 | 180 | 11,462 | 12 | 674,697 | 0 | 0 |
| 190 | 181 | 10,420 | 11 | 485,853 | 0 | 0 |
| 191 | 180 | 1,572 | 12 | 111,708 | 0 | 0 |
| 191 | 181 | 1,441 | 11 | 80,730 | 0 | 0 |

All 24,895 indicated intervals were decided in 1,352,988 growth visits. A reversed or isometric copy has the same admissible assignments and tails. Applying the shortening lemma at the one tested length of matching parity proves the bound for every larger interval. It follows that every such retained interval in a prospective 192-edge snake leaves at least thirteen outside edges. [190-edge donors at 180](short-192-trim10-0-1042-cap100000.json) · [190-edge donors at 181](short-192-trim9-0-1042-cap0.json) · [191-edge donors at 180](records-192-trim11-0-131-cap0.json) · [191-edge donors at 181](records-192-trim10-0-131-cap400000.json)

In eight dimensions the 95-edge suffix of the 96-edge donor 901 accepts two free edges at the left and one at the right to reconstruct Carlson's 98-edge optimum. This donor is outside the 96-edge windows of Carlson's snake. Across eleven 96-edge sources, seven of 22 labelled 95-edge intervals and 35 of 99 labelled 88-edge intervals admitted a 98-edge construction. Each saved witness is isometric to Carlson's snake. Its least set of forced corner changes is empty. The four-dimensional construction above exhibits an extension for which two changes are essential. [Eight-dimensional 95-edge intervals and witnesses](q8-98-trim1-0-11-cap0.json) · [Eight-dimensional 88-edge intervals](q8-98-trim8-0-11-cap0.json)

## Longer paths from facet constructions

The 188-edge facet list contains 6,558 different shapes, of which 5,379 are absent from all 188-edge windows of the archived 190- and 191-edge snakes. The corresponding 189-edge list contains 2,616 shapes, of which 1,434 lie outside all such windows. Donor labels identify the earlier ledger and its row number. [Shared source reader](seedpaths.py)

Taking the entire 189-edge donor, allowing all simultaneous corner choices in it, and appending one free edge produced a 190-edge snake for **17 of the 1,434** outside donors. The recovered witnesses all match the 190-edge archive. Their original unaltered donors cannot extend at either end, since the earlier literal search exhausted the family and all its 190-edge returns were archived. All 1,434 donors were also searched for two free edges. None reached 191. Any longer path retaining the entire modified core could be truncated to 191 by deleting exterior vertices. Thus the exact maxima allowing all these corner changes and freely regrown ends are **189 for 1,417 donors and 190 for the remaining 17**. The 17 reconstructions comprise 15 different archived 190-edge shapes. [Complete decision at 191](facet189-outside-191-trim0-0-1434-cap0.json) · [All 17 vertex sequences and their source changes](facet189-outside-190-trim0-0-1434-cap0.json)

For 2,508 of the 5,379 outside 188-edge donors, simultaneous corner changes allow at least one freely appended edge. One witness per successful donor was retained. Among these, 25 witnesses represent 22 distinct 189-edge shapes outside the original 2,616-shape closure. Nineteen of the 22 occur among a further 806 shapes in Round 300. **Three are absent from all 3,422 of these 189-edge snakes and from all 1,794 distinct windows of the archived 190- and 191-edge snakes.** They use one, two and two mandatory corner changes respectively. Reversal, coordinate permutations and translations are allowed in these comparisons. Alternate outputs for a previously successful donor might supply further shapes. [Three constructions, including every vertex and corner](189-reconstructions.json) · [All 5,379 donor decisions](facet188-outside-189-trim0-0-5379-cap0.json) · [Comparison with both earlier lists](new189.py)

The same construction reached no 192-edge snake under the wider cut choices below. All recorded cases finished.

| Source donors | Donor edges removed in total from its ends | Retained interval edges | Free exterior edges | Labelled retained intervals |
|---|---:|---:|---:|---:|
| 5,379 at 188 edges | 2 | 186 | 6 | 16,137 |
| 5,379 at 188 edges | 5 | 183 | 9 | 32,274 |
| 1,434 at 189 edges | 2 | 187 | 5 | 4,302 |
| 1,434 at 189 edges | 7 | 182 | 10 | 11,472 |

[188-edge donors, two removed](facet188-outside-192-trim2-0-5379-cap0.json) · [188-edge donors, five removed](facet188-outside-192-trim5-0-5379-cap40000.json) · [189-edge donors, two removed](facet189-outside-192-trim2-0-1434-cap0.json) · [189-edge donors, seven removed](facet189-outside-192-trim7-0-1434-cap60000.json)

## Constructing 190 from two donors whose literal maxima are 189

The two 189-edge facet donors at rows 242 and 117 of the second-generation Round 299 ledger can be placed so that they agree everywhere except at positions 155 and 157 (positions start at zero). Each has zero possible extension at either end. In particular, the greatest length of any snake containing either entire literal donor is exactly 189. This follows directly by checking the nine neighbours of each endpoint.

The common final vertex is 185. To append its neighbour 184, the first donor's vertex 440 at position 155 must be replaced by the second donor's 400. The second donor's vertex 176 at position 157 is also adjacent to 184, so the first donor's 416 must be retained there. The resulting mixed sequence followed by 184 is a 190-edge induced path, isometric to archived path 654 at that length. The two parents, their exact translations, permutations and orientations, and all 191 vertices of the constructed snake are recorded. [Construction and placements](crossover-190-construction.json) · [Direct check of both maxima and the reconstruction](cross_example.py)

We also crossed each of the three new 189-edge reconstructions with every 189-edge donor in the 2,616-shape facet closure that has the same distance between its endpoints, in each donor orientation. A translation and coordinate permutation align the endpoints exactly. Within each of the two classes of coordinates, according as the endpoints differ or agree there, the three placement rules order coordinates by first transition, last transition or first occurrence when reading outwards from the middle. The resulting 7,530 ordered pairs for each rule were searched over all choices of parent at every core position and all distributions of three free edges. Across 22,590 labelled placements there were 66,117 growth visits. Every search completed and none reached 192. Other placements and other pairs of source snakes remain possible. [First transitions](cross-new189-facet189-192-m0-0-2616-cap0.json) · [Last transitions](cross-new189-facet189-192-m1-0-2616-cap0.json) · [Central transitions](cross-new189-facet189-192-m2-0-2616-cap0.json) · [Recombination and literal checking](crossover.py)
