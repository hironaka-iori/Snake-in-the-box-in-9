# Independent audit of the 91-edge retained interval

The five selected eight-dimensional donors are 30, 49, 59, 69 and 73 in the [parent catalogue](../../248-rooted-arm-capacity/parents.json). Each has six labelled windows of 91 edges. A nonterminal return is a later visit to the retained facet, on one of the two sides of the main run, followed by another departure. Both ends of the returning component therefore have vertical edges.

## Enumeration of the native facet

For each labelled window, start with its 92 vertices. An extra vertex adjacent to an interior vertex would give that interior vertex degree at least three. An extra vertex adjacent to both ends would close a cycle. Enumerate every subset of the remaining possible vertices. Require that the induced graph in the native facet is a union of paths, including possible isolated vertices. The component containing the window is the main run.

Any vertical edge can meet a native component only at an end. A connected snake with a return must attach every component to at least one vertical edge. Two vertical edges over adjacent native sites would create a square; such pairs are impossible. A singleton component must be a global endpoint, and a component of two vertices cannot admit vertical edges at both ends. Enumerate the remaining choices of vertical edges, require two on an off-main component and discard choices with more than two native endpoints. Before counting, transfer main runs containing an older excluded central interval from Rounds 282 or 284, or a 92-edge nonterminal-return interval from Round 322. The original 91 edges can occupy any position in the main run.

Direct enumeration of 2,272 labelled candidate subsets gives 281 labelled choices of vertical edges in 22 windows. Every main run uses all eight coordinates. Relabelling coordinates by order of first occurrence in both directions of traversal, then taking the smaller representation, therefore accounts for all translations, permutations and reversals. The results are 80 inequivalent native occupancies and 238 inequivalent choices of vertical edges. Two implementations agree on every window's occupancy list, every occupancy's choices of vertical edges and every choice's native endpoints. [Direct enumeration](native_sets.py) · [Direct output](native-subsets.json) · [Independent comparison](minimal_spans.py) · [Counts](agreement.json)

## Why lengths 193–196 must also be considered

All 80 occupancies have a unique off-main component of more than one vertex. Its length is two or three edges. The main run has 91 or 92 edges. Every other native component is an isolated global endpoint. Orient the full snake so that it goes from the main run to the returning component. The part between their respective vertical crossings lies entirely in the opposite facet, since an intervening native component would have to be a global endpoint. Let that opposite-facet path have \(m\) edges. Its projection is an induced path in the eight-dimensional cube, so \(m\leq 98\) by the published exhaustive upper bound. [Östergård and Pettersson](https://doi.org/10.1007/s00373-014-1423-3)

Take the subpath beginning at the far end of the main run and ending at the first opposite-facet vertex after the returning component. It contains three vertical edges. If the two native lengths are \(e\) and \(r\), its length is \(s=e+r+3+m\). Any containing snake with at least 192 edges has a 192-edge subpath containing this entire segment whenever \(s\leq192\). This subpath retains the original 91-edge window and both crossings of the returning component. Its other native components can change when the ends are trimmed, which is why the 192-edge census covers every occupancy for the window.

For \(s>192\), the chosen segment itself is a witness and \(s\leq196\). Write \(u,v\) for the projections of the ends of the opposite-facet path. Bipartiteness requires \(m\equiv d(u,v)\pmod2\). The full segment begins at the unused main tip and ends in the opposite facet over the unused returning tip. When \(s\) is even, the endpoints determine the colour with one extra vertex. With odd \(s\), the two colour classes have equal size. Deleting singleton endpoints and then applying these constraints leaves 72 native occupancies and 177 length-and-colour cases. The independent enumeration agrees on every ordered pair \((u,v)\) in every case. [Cases](../native/minimal-candidates.json) · [Independent comparison](minimal_spans.py)

| Segment length in edges | 193 | 194 | 195 | 196 |
|---|---:|---:|---:|---:|
| Native occupancy and colour cases | 63 | 81 | 26 | 7 |

For the final 91 edges of donor 59, three possible native occupancies remain, without singleton endpoints. Their longer-span counts are respectively two, two and four. A proof excluding every length of at least 192 for this particular window requires the six 192-edge occupancy-and-colour exclusions plus its eight longer minimal-span exclusions, or a direct at-least-192 proof.

All six fixed-length and all eight longer cases for this window have replayed contradiction certificates. Thus a snake containing the final 91 edges of donor 59 and making a nonterminal return to that facet has at most 191 edges. Across the 30 windows, 38 of the 177 longer cases have replayed contradictions. Together with the 192-edge evidence and inherited cases, these establish the all-length exclusion for 18 labelled windows in the Round 323 ledger. [Longer case results](minimal-decisions.json) · [Per-window coverage and unresolved cases](coverage.json) · [Certificate archives](proofs/)

The [upper-bound audit](contributor.md) concerns unrestricted paths. The 91-edge census and the minimal-span argument concern only nonterminal returns through the five named donors.

## Shortest possible nonterminal returns

At any containing length, a return requires an off-main component with at least two edges. Its sites are at distance at least two from every site of the retained interval. If the graph on these uncontacted sites has maximum degree at most one, the return is impossible. The following census uses this obstruction or gives an explicit containing path for every labelled interval. Offsets start at zero. [All offsets, uncontacted edges, shortest lengths and witnesses](return-existence.json) · [Construction and exhaustive 91-edge minimum check](return_existence.py)

| Retained edges | Windows admitting a return | All labelled windows |
|---:|---:|---:|
| 89 | 40 | 40 |
| 90 | 32 | 35 |
| 91 | 24 | 30 |
| 92 | 12 | 25 |
| 93 | 2 | 20 |
| 94 | 0 | 15 |
| 95 | 0 | 10 |
| 96 | 0 | 5 |

Every shorter interval is contained in a feasible 89-edge window. At 90 edges the three exceptions are offset 3 of donors 30, 49 and 59. At 91 edges the six exceptions are offsets 2 and 3 of these same three donors. Each of the other 24 windows has a return in exactly 98 edges at the shortest.

For an interval of \(e\) edges, the native main run has at least \(e\) edges. Its first nonterminal return has at least two native edges and requires three crossings when counted from the main run. The intervening opposite-facet path has at least two edges, because its ends project to different native components and consequently have Hamming distance at least two. The total is at least \(e+7\).

Equality therefore requires using the exact prescribed interval and a returned path of exactly two edges. For each such native path, each pair of orientations and candidate bridge endpoints \(u,v\), delete from the opposite facet the projections of the selected native sites other than \(u,v\), together with the closed neighbourhood of the final crossed tip \(y\). Any shortest path between \(u,v\) in the remaining graph is induced. Lifting it to the opposite facet gives a snake, verified against all vertex pairs. All 110 feasible windows attain \(e+7\) except the 92-edge windows at offset 3 of donors 69 and 73. Neither admits an equality construction; both attain \(e+8=100\). For the 91-edge cases, a second calculation enumerates all 137 labelled choices of a main and returning component before any substitutions from earlier rounds, including extensions of the main run, and checks all 548 orientations.

## Sharp thresholds for longer and repeated returns

A returned component of at least four edges contains an induced five-vertex path in the uncontacted graph. No 91-edge window has such a path. At 90 edges, exactly 12 windows do, and all 12 have explicit containing snakes whose returning components have four edges. For donors 30, 49 and 59, the eligible offsets are 0 and 6. For donors 69 and 73, they are 0, 3 and 6.

Two distinct nonterminal returning components would contain two vertex-disjoint induced three-vertex paths in the uncontacted graph, with no edge joining the two paths. None of the 35 windows of 90 edges has such a pair. Hence retaining 90 consecutive edges of any of the five donors permits at most one nonterminal return, at any total length. At 89 edges exactly nine windows contain such a pair, and each has an explicit snake with five crossings and two nonterminal returns. The offsets are 0 for donors 30, 49 and 59 and 0, 3 and 7 for donors 69 and 73. For donor 59 at offset 0 there are two distinct pairs of native three-vertex paths.

The positive constructions connect prescribed native runs with opposite-facet paths, successively excluding the neighbourhood of each completed opposite component from the next. Each recorded vertex sequence satisfies the full nine-dimensional induced adjacency condition. These constructions establish sharpness at the indicated retained length. [Native configurations and explicit positive witnesses](longer-returns.json) · [Enumeration and construction](longer_returns.py)
