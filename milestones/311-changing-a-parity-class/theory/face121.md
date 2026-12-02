# The remaining 121-vertex facet

A 192-edge snake restricted to a 121-vertex facet of \(Q_9\) would induce a linear forest in \(Q_8\) with at most 25 components and at most two components of order one or two. At least five internal coordinates would each split the forest into sets of 60 and 61, and at least five vertices would lie outside every saturated \(Q_8\) forest. [Proof of these necessary conditions](../../310-recombining-missing-face-snakes/theory/snake-facets.md)

## Reconstruction from overlapping 61-vertex facets

Choose one of the five splits and denote its known 61-vertex layer by \(A\subset Q_7\). Its 60-vertex partner is \(B\subset Q_7\). The dimension-seven stability theorem represents \(A\) by a unique saturated \(U\) with either three deletions or four deletions and one outside addition. There are exactly **1,630 isometry classes of 61-vertex induced linear forests in \(Q_7\)**. Classified by the six saturated templates in the established order, the respective numbers are 871, 451, 189, 94, 18 and 7. Each class is enumerated under the full stabiliser of its unique template. Its labelled multiplicity equals that within-template orbit size times the number of labelled templates of the type. The sum is 397,775,616, and the sums at every component count agree with the earlier direct counting method. [Layer representatives and multiplicities](layers61.json) · [Enumeration](layers61.py) · [Seven-dimensional census](../../309-rebuilding-the-missing-face/dense/q7.json)

At least four of the seven coordinates internal to these layers must themselves define another dense 61-vertex facet. Choose four such coordinates and their dense sides. For one of them, let \(I\) denote the known six-dimensional slice of \(A\). The unknown corresponding slice \(J\) of \(B\) has \(61-|I|\) vertices. There must be adjacent saturated six-dimensional templates \(V,W\) forming a saturated \(Q_7\), with

$$
|I\setminus V|+|J\setminus W|\le1 .
$$

All such pairs \(V,W\) occur among the 9,424 labelled saturated \(Q_7\) masks. If \(|I\setminus V|=1\), every point in \(J\) must belong to \(W\). If \(I\subseteq V\), one further outside point is possible. In either case, no point in \(J\) may project to a degree-two vertex of \(A\). An occupied degree-two site in \(W\) above a vertex of \(A\) forces deletion of that site or one of its two neighbours unless the degree had already fallen after deletions.

The four chosen six-dimensional slices cover all but eight sites of \(B\), since their common opposite intersection is a three-cube. Exact agreement on overlapping slices and arbitrary choice on these last eight sites therefore cover every possible \(B\). The remaining decisions are whether the resulting 121 sites have the necessary component orders, whether they induce a forest, and how their visits can be connected through the opposite eight-dimensional facet. The sufficiency of these finite choices is proved by taking the slices of any hypothetical example. No exclusion at 121 follows from this reduction alone.

An equivalent source of the possible pairs \((I,J)\) is the set of all fourteen oriented cuts of each of the 1,630 seven-dimensional representatives. Align the first six-dimensional component \(I\) by every admissible six-cube isometry, applying the same transformation to \(J\). This gives at most 22,820 source pairs before relative placement and supplies an independent way to enumerate compatible cross-sections.
