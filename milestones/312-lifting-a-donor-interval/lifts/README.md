# Lifting an interval and changing one vertex

Let $P=(p_0,\ldots,p_L)$ be an induced path and let $e$ be any coordinate bit. For $0\le i\le j\le L$, use the walk

$$
p_0,\ldots,p_i,\quad
p_i\mathbin{\oplus}e,\ldots,p_j\mathbin{\oplus}e,\quad
p_j,\ldots,p_L.
$$

It has $L+2$ edges. Crossings of $e$ inside the translated interval are allowed. One chronological vertex may then move while preserving consecutive adjacency. At an interior position whose neighbours are distinct, its only alternative is the opposite vertex of their square. At an endpoint every neighbour of the adjacent path vertex is available for consideration.

## Exact repair criterion

A defect is a pair of nonconsecutive indices whose vertices coincide or are adjacent. A single vertex change can repair the walk precisely when either the walk has no defect, or every defect shares a common index $s$ and a replacement for $p_s$ has distance one from its chronological neighbours and distance at least two from every other retained vertex. All pairs disjoint from $s$ retain their original distances. For an interior replacement with coincident chronological neighbours the defect between those neighbours already prevents a repair at $s$.

For $j-i\ge2$, all defects involve one translated vertex with original index $k\in[i,j]$ and one retained vertex with original index $h\le i$ or $h\ge j$. Therefore form the pairs $(k,h)$ for which $\mathrm d(p_k\mathbin{\oplus}e,p_h)\le1$ and discard $(i,i)$ and $(j,j)$, the intended crossing edges. If the remaining pairs form a star, either all $k$ agree or all $h$ agree. An interval of one edge additionally has a defect between the two original ports. A zero-edge interior interval has two copies of its original vertex, each adjacent to an incorrect old neighbour, so no one index meets all three defects. A zero-edge interval at a donor endpoint is checked directly.

Five two-dimensional prefix sums count the pairs and sum $k,k^2,h,h^2$ over each pair rectangle. For $m>0$ pairs, equality $m\sum k^2=(\sum k)^2$ detects a common translated index. The corresponding equality in $h$ detects a common retained index. There are at most $n+1$ conflicts incident with a fixed translated or retained vertex in $Q_n$, since a cube vertex has precisely $n$ neighbours. These operations decide all intervals for a prescribed donor and coordinate in quadratic time apart from explicitly inspecting the possible replacements. Each reported path is independently checked against every pair of vertex indices. [Interval calculation](Lifts.cs) · [Replay and witness verification](lift.py)

## Positive construction in nine dimensions

The previous round's sixteen local constructions provide a two-edge gain in the reverse direction. In the representative case, lift the donor subpath $(68,64,65)$ by bit 8 and move the distinct earlier corner 9 to 45. The result replaces that subpath by $(68,76,72,73,65)$ and recovers the original 189-edge donor. The remaining placements use the same coordinates or an interchange of bits 32 and 64. [Original sixteen 187-edge paths](../../311-changing-a-parity-class/transplant/four-omissions.json)

All sixteen 189-edge donors were recovered by a separate search from their sixteen 187-edge counterparts. Exactly sixteen moves succeeded among 2,558,304 choices of interval and coordinate. In $Q_8$, four moves from three of eleven 96-edge donors attain the 98-edge optimum. Two moves from donor 16 cross the chosen lift coordinate. Donors 15 and 17 each supply one move. [Nine-cube constructions](marked187-0-16.json) · [Eight-cube census](eight96-0-11.json)

## One changed position in the record catalogues

| Donor edges | Donors | Interval and coordinate placements | Placements with a nonempty defect star | Possible centres examined | Valid completions |
|---:|---:|---:|---:|---:|---:|
| 190 | 1,042 | 171,955,008 | 839 | 915 | 0 |
| 191 | 131 | 21,844,512 | 4 | 4 | 0 |

None of these lifted walks was already induced. Consequently this operation cannot construct a 192-edge snake from any of the 1,042 donors or a 193-edge snake from any of the 131 donors, even when one chronological vertex may be replaced. The 190-edge catalogue is the one used in the earlier donor-overlap calculations. [190-edge donors 0–349](near190-0-350.json) · [350–699](near190-350-700.json) · [700–1,041](near190-700-1042.json) · [191-edge donors](records-0-131.json)

## Allowing two changed positions

Every defect has at least one changed end, so the changed positions form a vertex cover of the defect graph. Fix any defect $xy$ and try changing $x$ and changing $y$. Once a first position $s$ is chosen, every defect avoiding $s$ must have a common second end $t$. This lists all two-position covers in which neither chosen position suffices alone.

If $s$ already meets every defect, there is no restriction on the second position from the intermediate walk. For a second position nonadjacent to $s$, the old chronological neighbours of $s$ remain fixed. For each replacement at $s$, a remaining defect must involve the second position. Two different remaining conflicts against two unchanged positions therefore exclude that replacement. The two chronological neighbours of $s$ are examined separately as potential second positions.

For separated changed positions, their individual chronological neighbours are fixed. Enumerate each possible replacement and check the distance between the two replacements. For two adjacent internal positions, the fixed bounding vertices are three steps apart in the proposed path and cannot be adjacent in the cube. Their Hamming distance must therefore be three. Enumerate the six orders of the three differing coordinates. An adjacent pair meeting a path endpoint has just one fixed outer neighbour, so enumerate both steps from it. In each case check all distances to the remaining vertices. This includes adjacent changes for which neither single change preserves the path. [Two-position calculation](Two.cs) · [Independent four-cube comparison](four_cube.py)

Every one of the 193,799,520 placements in the table was examined with two changes allowed. On the 190-edge donors, 173,342 nonempty defect graphs admitted a cover of size at most two. The 191-edge donors had 20,593 such placements. No placement had an induced completion at its respective target of 192 or 193. Thus every induced path of the target length differs from each corresponding intermediate lifted walk at **at least three chronological positions**. [190-edge donors 0–349](near190-0-350-two.json) · [350–699](near190-350-700-two.json) · [700–1,041](near190-700-1042-two.json) · [191-edge donors](records-0-131-two.json)

In the four-cube, checking all 168 placements from the two inequivalent five-edge donors against all 384 labelled, oriented seven-edge snakes gave 58 positive and 110 negative placements, exactly as in the cover calculation. Both adjacent and separated changes can be necessary. In the eight-cube, 42 placements of the eleven 96-edge donors admit a 98-edge result when two positions may change. Donors 15, 16, 17 and 901 contribute 11, 16, 11 and 4 placements, respectively. Donor 901 gives four cases which require two changes. Two alter both endpoints, and two alter the first two chronological positions. The two crossed-coordinate one-change moves on donor 16 translate the entire donor. [Four-cube controls and explicit examples](four-cube.json) · [All four one-change constructions](eight96-0-11-all.json) · [All 42 two-change placements and paths](eight96-0-11-two-all.json)

## A two-coordinate translation gains four edges

Translate the interval by the sum of two distinct coordinate bits. At either port the old and translated vertex have Hamming distance two. Choose either order of the two steps at each port independently. Permit one arbitrary changed chronological position after both connectors are inserted. For an $L$-edge donor the resulting walk has $L+4$ steps.

For a fixed left interval endpoint $i$ and a moving right endpoint $j$, every conflict between translated index $k\in[i,j]$ and a retained old index $h\le i$ persists for all subsequent right endpoints. If these persistent defects have no common index, a single vertex change can never repair the interval or any of its extensions to the right. For each remaining interval, collect its defects against the retained right arm as well. A nonempty set of such defects must have a common centre. For all four port orders, intersect the possible centres with the ends of every additional defect involving a connector vertex. An interval of one edge includes the old-port chord. For an interval of zero edges, the two copies of the port repeat. If the intermediate connector vertices coincide, they give a disjoint second repetition. If they differ, the left copy of the port touches the right connector and the right copy touches the left connector. The two defects are disjoint, so a single correction cannot suffice. [Four-edge construction search](FourMore.cs) · [Independent witness checking](four_more.py)

All 240 choices of lift and port order for the four-cube's three-edge donor were compared with all 384 labelled seven-edge snakes. One choice was already induced and eight further choices admitted a single repair. In the eight-cube, three placements reach 98 from one of 25 inequivalent 94-edge windows of the eleven 96-edge donors. All three change an endpoint, and their translated intervals have 93 or 94 edges. [Four-cube comparison](plus4-q4-0-1.json) · [Eight-cube constructions](plus4-eight94-0-25.json)

| Donor edges | Target edges | Donors | Interval and translation choices | Choices including both port orders | Nonempty defect graphs with a common centre | Induced results with up to one change |
|---:|---:|---:|---:|---:|---:|---:|
| 188 | 192 | 6,558 | 4,238,960,040 | 16,955,840,160 | 187 | 0 |
| 189 | 193 | 3,754 | 2,452,187,880 | 9,808,751,520 | 0 | 0 |

Consequently every candidate 192-edge path from the 188-edge catalogue and every candidate 193-edge path from the 189-edge catalogue requires at least two changed chronological positions after this four-edge lift. For the 189-edge donors, the defect graph itself excludes every one-position repair before inspecting possible replacement vertices. All numerical bounds concern these specified donor catalogues. [Reconciled counts](plus4-coverage.json) · [188-edge donors 0–649](plus4-pool188-0-650.json) · [650–2,199](plus4-pool188-650-2200.json) · [2,200–4,299](plus4-pool188-2200-4300.json) · [4,300–6,557](plus4-pool188-4300-6558.json) · [189-edge donors 0–1,799](plus4-pool189-0-1800.json) · [1,800–3,753](plus4-pool189-1800-3754.json)
