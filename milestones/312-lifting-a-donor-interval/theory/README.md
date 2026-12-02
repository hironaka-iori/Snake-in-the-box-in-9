# One or two hidden coordinates during an interval lift

Let \(P=(p_0,\ldots,p_L)\) be a donor snake. Choose two positions \(i\le j\) and a unit coordinate vector \(e\). Duplicate \(p_i\) and \(p_j\) in order, flipping the \(e\)-coordinate on the interval between the duplicates. The resulting walk \(W=(w_0,\ldots,w_{L+2})\) is the [ordinary interval lift](../lifts/README.md). Its vertices may have chords or repetitions. A free position is one chronological vertex at which the replacement may be any cube vertex consistent with the final induced path. Both endpoints are allowed.

## One hidden coordinate gives precisely the ordinary model

**Theorem.** At every position independently allow either \(w_t\) or \(w_t\oplus e\); optionally allow one free position. Up to a single translation by \(e\), the resulting induced paths are exactly the ordinary interval lifts followed by an optional change at one position. The intermediate choices need not even form a walk.

**Proof.** All cube steps reverse Hamming-weight parity. Hence for any candidate final path \(Q=(q_t)\), the parity of \(q_t\oplus w_t\) is independent of \(t\). At an ordinary position this determines the only possible offset, either \(0\) at all ordinary positions or \(e\) at all of them. Translate the entire second case by \(e\). The free position remains unrestricted, and all other positions agree with \(W\). Conversely, every ordinary solution is allowed. This proof works for any pair of proper walks and any preassigned free positions, since the same global parity comparison holds throughout the final walk. In particular an original step along \(e\) supplies no additional flexibility: changing the offset across it gives distance zero, whereas doing so across a different step gives distance two. Both inserted steps themselves have the same property.

## Two hidden coordinates admit an exact reconstruction

Choose two distinct coordinate vectors \(a,b\), independently of \(e\), and allow all four copies of \(w_t\) differing only in \(a,b\). By the same parity argument and an optional uniform translation by \(a\), every ordinary position has the two choices

$$
q_t=w_t\oplus x_t g,\qquad x_t\in\{0,1\},\qquad g=a\oplus b .
$$

For each pair \(s<t\), let the accepted distances be \(\{1\}\) if \(t=s+1\) and the integers at least two otherwise. Equal bits give distance \(\operatorname{wt}(w_s\oplus w_t)\); unequal bits give \(\operatorname{wt}(w_s\oplus w_t\oplus g)\). If neither distance is allowed that pair is impossible. If exactly one is allowed, it specifies \(x_s\oplus x_t=0\) or \(1\). If both are allowed the pair imposes no restriction. Thus an exact solution without free positions is obtained by colouring the signed constraint graph, provided every parity equation around a cycle is consistent and no pair is impossible. In a proper unmodified walk, switching bits across a transition is possible precisely when its coordinate is \(a\) or \(b\); the switch exchanges those two coordinate labels.

**One free position.** A pair impossible for both choices must meet the free position. If no pair is individually impossible but a cycle of equations is inconsistent, the free position must belong to that cycle. The union of two search-tree paths witnessing the contradiction also suffices as a list of candidate positions. On deleting a candidate \(h\), colour each remaining component. Its only ambiguity is a common flip. A permissible replacement \(v\) is next to one of the two possible copies of a fixed chronological neighbour, giving at most \(2n\) candidates. Against each ordinary position \(t\), the distances from \(v\) to its two possible copies allow both choices, neither choice, or prescribe its component flip. Consistent prescriptions give the path, including for an endpoint hole. This proves completeness for arbitrary pre-repair choices, with no assumptions on how many donor intervals change. The implementation keeps one representative solution per feasible chart. [Signed-graph solver](Copies.cs) · [Independent path validation](copies.py)

## A strict separation in eight dimensions

Use axes \(0,\ldots,7\). The first six axes form three pairs. In the three-cube take the Gray path with transition word \(A,B,A,C,A,B,A\). Replace each step by the two coordinate flips of its pair to obtain a 14-edge path in the six-cube. Its even-indexed vertices encode the eight distinct Gray vertices with both bits in each pair equal. Every intervening vertex has exactly one unequal pair and is adjacent to only its two endpoint codewords. Distinct vertices of like parity cannot be adjacent; the intermediate vertices are distinct because they identify their Gray edge. Hence the 14-edge path is induced.

At the six internal even-indexed base vertices insert a transition on axis 6. This gives a 20-edge induced donor. Insert axis 7 at the two remaining even-indexed vertices, its ends. In the order of the eight even-indexed base vertices, take the final transition labels

$$
7,\ 6,\ 6,\ 7,\ 6,\ 7,\ 6,\ 7 .
$$

The target has 22 edges. Its base projection is unchanged, and its two inserted endpoint transitions still use axis 7. The intervening reassignment of two axis-6 steps to axis 7 is an allowed two-coordinate lift. For both paths a doubled base vertex has a single internal edge above it. No adjacent base vertices are doubled, and over each pair of consecutive base vertices exactly one cross-edge occurs. The inducedness of the base path rules out any other pair of adjacent fibres.

The donor uses coordinate 6 six times. In the target every coordinate is used at most four times. In a one-coordinate interval lift the transition word acquires two equal symbols. At a single interior corner replacement between distinct neighbours the only alternative exchanges its two transition symbols. If the neighbours coincide, no induced repair at that corner is possible. An endpoint change can remove just one occurrence. Thus every path given by the single-coordinate model on this donor uses some axis at least five times, whatever its insertion axis, interval, translation, coordinate permutation or reversal. The target proves that two hidden coordinates give a strictly larger model already in \(Q_8\). [Coordinate lists, transition counts and pair checks](strict-q8.json)

## Complete enumeration on the single-centre placements

For each of the 839 single-centre defective placements selected from all 1,042 archived 190-edge donors, and all four from the 131 archived 191-edge donors, all 36 hidden coordinate pairs were tried. The inserted coordinate could be one of these two or independent of them. Every copy assignment and one arbitrary free position were permitted. The 30,204 charts on the former donors gave no 192-edge path. The 144 on the latter gave no 193-edge path. In total 115,352 positions from inconsistent constraints required examination as possible free vertices. These are complete decisions for the selected placements. On the eight-dimensional donor above, both an ordinary induced lift and a lift with a square chord produced 22-edge snakes using only two-coordinate copies. [190-edge decisions](near190-0-1042-star.json) · [191-edge decisions](records-0-131-star.json) · [Eight-dimensional reconstructions](control-0-1-star.json)

## All interval lifts with at most three defective pairs

A defective pair consists of two nonconsecutive positions that are equal or adjacent. The ordinary lift has valid consecutive edges, even when the donors' joining positions coincide. All placements having at most three defective pairs, together with every placement whose defects have a common index, were reconstructed under all two-coordinate choices and one free position. The first category includes disconnected sets of defects. The following counts exclude every single-centre placement from the two- and three-defect columns. No original unmodified lift at these lengths was induced, and every one-defect placement has a common index.

| Donor length | Donors | All single-centre placements | Two other defects | Three other defects | Distinct placements | Hidden-pair decisions |
|---:|---:|---:|---:|---:|---:|---:|
| 190 | 1,042 | 839 | 3,404 | 38,855 | 43,098 | 1,551,528 |
| 191 | 131 | 4 | 355 | 4,366 | 4,725 | 170,100 |

Every one of the 1,721,628 decisions excluded a path at the corresponding target length, 192 or 193. The signed-equation contradictions required examination of 7,412,895 possible free positions across these decisions. The indexed placement comprises the donor, insertion coordinate and both donor positions; each placement has 36 choices of hidden coordinate pair. Distinct parameter choices may give isometric walks. [190-edge donors, two defects](near190-0-1042-d2-2-nonstar.json) · [Three defects](near190-0-1042-d3-3-nonstar.json) · [191-edge donors, two defects](records-0-131-d2-2-nonstar.json) · [Three defects](records-0-131-d3-3-nonstar.json)
