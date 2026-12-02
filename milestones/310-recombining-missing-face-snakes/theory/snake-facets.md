# Occupancy of an eight-dimensional facet of a 192-edge snake

If a snake of length 192 exists in \(Q_9\), the numbers of its vertices on the two sides of every coordinate lie between **72 and 121**. At 121 vertices, at least five vertices lie outside every saturated forest in that facet, and at least five of the eight remaining coordinates split the 121 vertices into sets of 60 and 61.

## Visits and saturated forests

Suppose the facet contains \(128-t\) vertices and its restriction has \(c\) components. Distinct components are distinct consecutive visits. At least three vertices on the other side separate consecutive visits, since a single vertex gives a repeated endpoint and two create a square chord. Therefore \(65+t\ge3(c-1)\). If \(t\le5\), [the stability theorem](../../309-rebuilding-the-missing-face/theory/outliers.md) gives a saturated \(U\) with at most one vertex outside it. Starting from at least 32 components, deleting \(t+b\) vertices and adding \(b\le1\) vertices loses at most \(t+2b\) components. Thus \(65+t\ge3(29-t)\), forcing \(t\ge6\). Interchanging the facets gives the lower bound.

For \(t=6,7\), suppose that \(b\le2\) vertices lie outside \(U\). Four of the six types have at least 48 components, giving \(c\ge48-t-2b\ge37\). The type made of 32 paths of order four has \(c\ge32-\lfloor(t+b)/4\rfloor-b\ge28\). Both exclude \(65+t\ge3(c-1)\). The remaining type has sixteen isolated vertices and sixteen paths of order seven. At least \(16-(t+b)-2b\ge3\) of its isolated vertices would remain isolated after the edits. A snake has at most two singleton visits to a facet, one at each terminal vertex. This proves the assertion about three outside vertices. [Six saturated types](../../308-rebuilding-two-arms/theory/README.md)

For the stronger conclusion \(b\ge5\), the first four types still give \(c\ge33\) at \(b\le4\), and the four-vertex paths give \(c\ge26\). Both exceed the allowed \(\lfloor(65+t)/3\rfloor+1\le25\). In the last type write \(I\) for its sixteen isolated vertices and \(Y=S\setminus U\). Let \(D_0\) be the number of deletions from \(U\setminus I\), and \(E_0\) the number of edges from \(Y\) to retained vertices of \(U\setminus I\). With \(t+b\) deletions and at most \(2b\) incidences at \(Y\), at most \(t+3b-D_0-E_0\) original isolated vertices can be deleted or supplied with an edge. At least fourteen must be dealt with. Thus

$$
|N(Y)\cap(U\setminus I)|\le D_0+E_0\le t+3b-14.
$$

The six-class representative with five-cube mask 434365980 gives the following counts of neighbours of a vertex outside \(U\). Lift this mask to eight coordinates by alternating with its complement according to the parity of the three added bits.

| Neighbours in \(I\) | Neighbours in \(U\setminus I\) | Outside vertices |
|---:|---:|---:|
| 0 | 6 | 48 |
| 1 | 5 | 32 |
| 1 | 6 | 32 |
| 4 | 4 | 16 |

Each outside vertex has at least four neighbours in \(U\setminus I\). Two distinct vertices in a cube have at most two common neighbours, so for \(b\ge2\) their joint neighbourhood there has size at least six. At \(b=3,4\) and \(t\le7\) the displayed upper bound is at most five, a contradiction. The smaller values of \(b\) were excluded above.

## Five balanced directions when the facet contains 122 vertices

In fact, any induced linear forest \(S\) of order 122 in \(Q_8\) either has at least five coordinates splitting it \(61+61\), or it has at most two vertices outside some saturated forest. Write \(k\) for the number of these balanced coordinates. The total deficiency is six, so for each unbalanced coordinate choose a facet of deficiency at most two. In dimension seven the forest there has a saturated completion. The chosen completions agree pairwise on intersections, whose deficiencies are at most two and whose one-sided saturation separation is four.

For any balanced coordinate \(i\), its two facets both have deficiency three. The one-outside theorem in dimension seven supplies saturated masks, one per facet, omitting at most one original point each. Write \(H_i\) for the parity-twisted sign of their union. Both restrictions to the \(i\)-facets are cubic, so \(H_i\) has degree at most four. On each chosen unbalanced facet, both \(i\)-restrictions agree with the prescribed completion there: on their common six-dimensional face the one-sided discrepancy is at most \(2+1<4\).

For two balanced coordinates \(i,j\), the four intersections have deficiencies \(a,3-a,3-a,a\) in a suitable order. Two opposite cells have deficiency at most one. On each of them the prescriptions from \(i\) and \(j\) have one-sided discrepancy at most \(1+1+1<4\), so they agree. Therefore the support of \(H_i-H_j\) must lie outside every chosen unbalanced facet and in just one of the two diagonals of the \(i,j\) table. It has at most \(2^{k-1}\) points. If \(k\le4\), this is at most eight, whereas every nonzero multilinear polynomial of degree at most four on \(Q_8\) has support at least sixteen. Thus all of the \(H_i\) agree.

If at least one balanced direction occurs, choose one of its facets in each such direction together with the prescribed unbalanced facets. The [facet extension lemma](../../309-rebuilding-the-missing-face/theory/outliers.md) produces a saturated \(U\). Each union of the two masks for a balanced direction agrees with all the chosen facets. Both the union and \(U\) have 128 vertices, so their possible discrepancy at the sole uncovered point vanishes. The two masks from any balanced direction then account for at most two original points outside \(U\). If \(k=0\), the chosen unbalanced facets alone give \(U\), leaving at most the uncovered point outside it. The preceding visit argument rules out both outcomes for a facet of a 192-edge snake.

## Ruling out 122

More generally, no induced linear forest of order 122 in \(Q_8\) has at most 24 components and at most two components of order one or two. The restriction of a 192-edge snake to a 122-vertex facet would have both properties: the 71 opposite vertices give \(c\le24\), and only the two terminal visits may have order less than three. The preceding balanced-direction argument uses only these properties for its exclusion of a nearby saturated forest. Hence a possible forest has some balanced direction.

Fix that direction. In either seven-dimensional layer the 61 selected vertices are covered by a saturated \(Q_7\) forest up to at most one outsider. Thus they are obtained by deleting three or four vertices from the layer template and, respectively, adding zero or one. Up to the symmetries preserving the layers, there are six possible first templates and 9,424 labelled second templates. Quotienting by a subgroup fixing the first template gives \(1,382+249+242+71+21+9=1,974\) relative placements. Seventeen have a saturated union: the entire forest would have at most two outsiders relative to that union, already excluded above.

For each other pair let \(G\) be the union of the templates in their two layers, including all cube edges between them. Remove up to four vertices per layer. Any remaining vertex of degree at least three requires deletion of its centre or a neighbour; merely deleting other vertices cannot repair it. A whole component can disappear only if every one of its vertices is deleted. Each outside addition can reduce the component count by at most one and attach to at most two short components. These necessary conditions leave 23 template pairs.

All components in these 23 graphs have at most fourteen vertices. On each component enumerate every retained subset. Discard subsets with excess degree or a cycle, then record the two deletion counts, the number of resulting components and the number with at most two vertices. Add the four quantities across components. For each pair of deletion counts \(d_0,d_1\in\{3,4\}\) there are \(b=d_0+d_1-6\) outside vertices to add. A feasible intermediate forest must have at most \(24+b\) components and at most \(2+2b\) short components. None of the 23 pairs has any such deletion. This proves the asserted exclusion without assuming an order for the component traversal or imposing any restriction on the opposite \(Q_8\) facet. [Complete finite ledger](facet122.json) ﾂｷ [Relative placements](facet122.py) ﾂｷ [Deletion enumeration](Facet122.cs)

A separate calculation generated the full stabiliser of each first template, reducing the same \(6\cdot9,424\) placements to 908 relative cases. After excluding seventeen saturated unions by the written argument, it considered all 891 others. It branched on individual degree-three stars and squares, then on remaining cycles. Once a graph became a union of paths, a scan along these paths counted all further ways to delete vertices from the two layers. There were no feasible cases. [Independent algorithm](replay122.py) ﾂｷ [Raw outcomes by first template](replay122.json)

## Five nearly balanced directions at 121

Suppose 121 vertices lie in one facet. Let \(k\) be the number of internal coordinates with a \(60+61\) split. For each other coordinate, the denser side has deficiency at most two and has a saturated completion. For each of the \(k\) directions, the denser facet has deficiency three, so it has a saturated prescription omitting at most one vertex. The intersection of a chosen facet of the first kind with any other chosen facet has deficiency at most two; the one-sided discrepancy there is at most three, strictly less than the separation four in \(Q_6\).

Suppose \(k\le4\). On the intersection of two chosen facets of the second kind, their parity-twisted cubics agree wherever any chosen facet of the first kind occurs. Their difference is supported on at most \(2^{k-2}\le4\) vertices of \(Q_6\). Any nonzero cubic there has support at least eight. Hence all chosen prescriptions agree and glue to a saturated \(U\). The outsiders all lie in the \(k\)-cube opposite the chosen full completions. Each dense side of the other \(k\) cuts contains at most one outsider. Relative to their common opposite corner \(z\), the sets of coordinates where the outsiders differ from \(z\) are therefore pairwise disjoint. Their number is at most \(k+1\), including a possible empty set. Five outsiders with \(k\le4\) require equality, \(k=4\), and the corner together with all its four immediate neighbours. Their induced graph has degree four at \(z\). This contradicts the lower bound of five outsiders, proving \(k\ge5\).
