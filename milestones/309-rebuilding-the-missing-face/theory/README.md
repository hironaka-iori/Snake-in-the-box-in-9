# Sharp completion thresholds for induced linear forests

In \(Q_n\), a saturated forest is an induced linear forest on \(2^{n-1}\) vertices. Its deficiency is zero. More generally, a forest \(S\) has deficiency \(d=2^{n-1}-|S|\). A completion is a saturated forest containing \(S\). For every \(n\ge6\), **every forest of deficiency at most \(n-5\) has a unique completion**, and the assertion fails at deficiency \(n-4\). Independently of existence, **every forest of deficiency less than \(2^{n-4}\) has at most one completion**, and ambiguity occurs at deficiency \(2^{n-4}\). In \(Q_9\), the greatest guaranteed deficiency is four, the first failure occurs at five, and the first ambiguous completion occurs at 32.

## Distance between saturated forests

Write \(\chi(x)=(-1)^{|x|}\) and \(g_A=\chi(2\mathbf1_A-1)\). For a saturated forest \(A\), every four-dimensional coordinate face contains eight vertices. Its alternating sum of \(g_A\) is therefore zero. All fourth mixed differences vanish identically, so the real multilinear degree of \(g_A\) is at most three. A nonzero multilinear polynomial of degree at most \(a\) on \(m\) Boolean variables has at least \(2^{m-a}\) nonzero values: fixing all variables outside a maximum-degree monomial leaves a polynomial with that same nonzero highest coefficient, so each such setting contains a nonzero value.

If saturated forests \(A,B\) in \(Q_m\) differ, \(g_A-g_B\) is nonzero exactly on \(A\mathbin{\triangle}B\). Since their cardinalities are equal,

$$
|A\setminus B|=|B\setminus A|\ \ge\ 2^{m-4}.
$$

This holds also at \(m=4\). The two verified five-dimensional representatives with masks 434365980 and 434562585 differ by replacing \(\{2,16\}\) by \(\{0,18\}\). Their alternating lifts to \(Q_n\) achieve equality for every \(n\ge5\). Their intersection is an induced linear forest with at least two completions. A common subset of deficiency strictly less than this distance can have only one. [Five-dimensional masks](../../308-rebuilding-two-arms/theory/direct_faces.json)

## All forests of small deficiency complete

Induct on \(n\ge6\). The case \(n=6\) is the established one-defect theorem. The cases \(d=0,1\) in higher dimensions are already covered. Suppose \(2\le d\le n-5\), so \(n\ge7\). A coordinate split is mixed if both its facets have positive deficiency. Otherwise, one facet is saturated and the other contains the entire deficiency.

There must be a mixed split. Otherwise, choose the fully deficient side of every coordinate and denote the resulting point by \(z\). Every four-face not containing \(z\) lies in a saturated facet and contains exactly eight vertices. In each parallel partition the remaining face has deficit \(d\). Give \(z\) an additional integer mass \(d\), allowing overlap with \(S\). Then

$$
H(x)=\chi(x)\bigl(2(\mathbf1_S(x)+d\mathbf1_{\{z\}}(x))-1\bigr)
$$

has degree at most three by the four-face sums. The polynomial \(H^2-1\) has degree at most six and is nonzero precisely at \(z\), since \(d\ge2\). A point indicator has degree \(n\), a contradiction.

Choose a mixed coordinate \(j\). In its two facets all deficiencies are between 1 and \(d-1\le (n-1)-5\). Complete each facet by induction; denote the union by \(U\). It contains \(S\) and has the required cardinality. For a second mixed coordinate \(k\), independently complete each of its facets. On every intersection of a \(j\)-facet and a \(k\)-facet these two choices give saturated forests containing the same original points. Indeed the intersection is a facet of each local completion, so has half occupancy. Its original deficiency is at most \(d-1\), because it lies in a mixed \(j\)-facet and deficiencies of its two halves add with non-negative terms. In dimension \(m=n-2\) the distance bound gives

$$
d-1\le n-6<2^{n-6}=2^{m-4}.
$$

The two induced completions agree there. Hence all \(k\)-facets of \(U\) are saturated forests. For a non-mixed direction \(k\), its full facet remains unchanged: the two intersections with the \(j\)-facets already have full cardinality. Thus at least one facet in every direction is a saturated forest, and both \(j\)-facets are.

To prove that \(U\) itself is a forest, put \(H=\chi(2\mathbf1_U-1)\). The \(j\)-restrictions have real degree at most three, so \(H\) has degree at most four. A nonzero quartic coefficient would survive on the saturated facet in any direction outside the monomial, since the degree is at most four. That facet has degree at most three. Thus \(H\) has degree at most three.

For each coordinate \(k\), choose one saturated facet and use variables \(t_k\) that are zero on the chosen sides. Each chosen facet's twist depends on at most four bits by the six-class theorem. Suppose \(H\) depends on all \(n\) coordinates. Setting \(t_k=0\) removes the dependence on at least \(n-5\) of the other variables \(i\). For each such pair \((k,i)\), the nonzero difference \(\partial_i H\) has degree at most two and is divisible by \(t_k\). Each \(i\) occurs for at most two choices of \(k\). Thus \(n(n-5)\le2n\). For \(n>7\) this fails. For \(n=7\), equality forces the difference in every variable to be a nonzero multiple of exactly two distinct other variables. Each variable then belongs to exactly one cubic monomial, which would partition seven indices into triples. Hence \(H\) has an inessential coordinate.

In that direction membership in \(U\) alternates. One facet is a saturated forest in dimension \(n-1\ge6\), whose complement is a translate by the six-class classification. The other facet is this complement and there are no crossing edges, proving that \(U\) is a forest. Its uniqueness also follows from the distance bound. [Single-defect base case](../../308-rebuilding-two-arms/defect/README.md) · [Six-class theorem](../../308-rebuilding-two-arms/theory/README.md)

## Sharp counterexample

For \(n\ge6\), let \(A\) consist of all vertices whose last \(n-1\) bits have even parity. It induces a perfect matching on its selected vertices, with every edge in the first direction. Add \(y=e_2\), which has \(n-1\) neighbours in \(A\), lying in mutually distinct matching components. Keep two of these neighbours and remove the other \(n-3\). This joins two distinct matching edges into one induced five-vertex path, with all remaining components disjoint edges or isolated vertices. The resulting forest has deficiency \(n-4\). A saturated completion \(B\) would differ from \(A\) by at most \(n-3\) deletions on the \(A\)-side. As \(n-3<2^{n-4}\), it must equal \(A\), which omits \(y\). No completion exists.

## Consequences

The number of labelled forests at deficiency \(0\le d\le n-5\) equals the [number of saturated forests](../../308-rebuilding-two-arms/theory/saturated.json) times \(\binom{2^{n-1}}d\). Each deletion is possible, and each forest has exactly one originating saturation. If \(n\ge7\) and \(m=2^{n-3}\), write \(s=m,3m/2,2m\) and \(B=2^{n-1}-s\). For \(0\le t\le n-4\),

$$
L(n,s-t)=B,\qquad L(n,s+t)=B-2t,\qquad L(n,2^{n-1}-t)=0 .
$$

Each of the three lower thresholds has a saturated type with at least \(n-4\) isolated vertices and as many nontrivial components with internal vertices. Delete \(t\) isolated vertices for the lower component count, or one internal vertex from each of \(t\) components for the higher count. For the highest threshold delete isolated vertices from a full parity class. Any better forest would have deficiency less than \(t\), hence would complete. Deleting fewer than \(t\) vertices changes the component count by fewer than \(t\). The four saturation counts \(m,3m/2,2m,4m\) are separated by more than \(2(n-4)\) for \(n\ge7\), which rules out better forests in all cases. These intervals specify \(7n-24\) distinct component-count optima for each \(n\ge7\), including 39 in \(Q_9\).
