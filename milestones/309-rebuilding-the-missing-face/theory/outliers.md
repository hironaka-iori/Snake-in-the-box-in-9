# Sharp bounds with several vertices outside the completion

Let \(S\) be an induced linear forest in \(Q_n\), with deficiency \(t=2^{n-1}-|S|\). For a half-occupied induced linear forest \(U\), the number of vertices of \(S\) outside \(U\) is \(|S\setminus U|\). Put

$$
R_s(n)=s(n-5)-\binom{s}{2},\qquad F_s(n)=R_s(n)+1 .
$$

**Theorem.** For \(s\ge1\) and \(n\ge s+6\), every forest of deficiency \(t\le R_s(n)\) admits exactly one saturated forest \(U\) with \(|S\setminus U|\le s-1\). At deficiency \(F_s(n)\) there is a forest for which no such \(U\) exists. For \(s=1\) the same assertion already holds for \(n=6\); for \(s=2\) it already holds for \(n=7\). The statement specifies an exact deficiency threshold in each stated dimension. It does not assert that the lower limit \(n\ge s+6\) is necessary for individual \(s\).

For \(Q_9\), the successive guaranteed thresholds for zero, one and two outside vertices are \(4,7,9\). The respective first failures occur at deficiencies \(5,8,10\).

## Extending saturated facets

For each coordinate choose one of its two facets. Suppose a saturated forest \(A_j\) is given in each chosen facet and they agree on every pairwise intersection. If \(n\ge7\), there is exactly one saturated forest \(U\) on the full cube restricting to these forests. To see this, use bits \(t_j\) with each chosen facet specified by \(t_j=0\). The local functions obtained by multiplying the global parity sign by \(2\mathbf1_{A_j}-1\) have real multilinear degree at most three. For any monomial of degree at most three, its coefficient in a local polynomial is independent of which coordinate outside the monomial was set to zero: compare on the pairwise intersection. These coefficients give a global polynomial \(H\) of degree at most three agreeing on every chosen facet.

The chosen facets cover all but one point, so \(H^2-1\) is supported on at most one point and has multilinear degree at most six. A nonzero point indicator has degree \(n\), so \(H\in\{-1,1\}\). On each chosen facet \(H\) depends on at most four variables by the six-class theorem. If every variable were essential globally, setting \(t_j=0\) would remove the dependence on at least \(n-5\) other coordinates. For a coordinate \(i\) removed in this way, the nonzero finite difference \(\partial_iH\) is divisible by \(t_j\). Its degree is at most two, so each \(i\) can be removed by at most two such settings. This gives \(n(n-5)\le 2n\). At \(n=7\), equality forces each \(i\) to belong to exactly one cubic monomial, which would partition seven indices into triples. Thus some coordinate is inessential.

The selected set \(U\) given by \(H=\chi(2\mathbf1_U-1)\) alternates membership along that coordinate. One facet is a saturated forest of dimension \(n-1\), and the other is its complement, a translate by the six-class theorem. There are no connecting edges. This proves existence. Since the chosen facets specify every point but one and fix the required total cardinality, uniqueness follows. [Five-dimensional classification and restriction proof](../../308-rebuilding-two-arms/theory/README.md)

## Gluing the lighter facets of a given forest

The case \(s=1\) is the [sharp completion theorem](README.md). Suppose \(s\ge2\) and assume the result with smaller \(s\). In each coordinate choose the facet with smaller deficiency; either may be chosen in a tie. Its deficiency is at most \(\lfloor R_s(n)/2\rfloor\), which is at most \(R_{s-1}(n-1)\). Thus each chosen facet has a saturated forest \(A_j\) with at most \(s-2\) vertices of the original facet outside it.

On the intersection of any two chosen facets, the original deficiency \(d_{ij}\) is at most the smaller-facet bound because deficiencies of two child faces are non-negative and sum to their parent's deficiency. The two restricted saturated forests each have cardinality \(2^{n-3}\) and their intersection contains at least \(2^{n-3}-d_{ij}-2(s-2)\) original vertices. Since

$$
\left\lfloor R_s(n)/2\right\rfloor+2(s-2)<2^{n-6},
$$

the one-sided minimum distance of distinct saturated sets in dimension \(n-2\) forces them to agree. The preceding lemma glues the \(A_j\) to a saturated forest \(U\).

For any facet \(H\), including the opposite facets originally left out, if its deficiency is at most \(R_r(n-1)\) for \(1\le r<s\), then at most \(r-1\) of its original vertices lie outside **this same** \(U\). Indeed, the induction hypothesis supplies such a local saturation \(V\) in \(H\). Intersect \(H\) with each chosen facet other than the parallel one. On that intersection the discrepancy between \(V\) and the chosen saturation on one side is at most \(d_{ij}+(r-1)+(s-2)\), still below \(2^{n-6}\). Their restrictions agree. The intersections cover all but one point of \(H\), and \(V,U\cap H\) have equal cardinality, giving equality there as well.

If \(S\setminus U\) had at least \(s\) elements, pick \(s\) of them. Some coordinate splits these chosen points into two non-empty parts, of sizes \(r,s-r\). The transfer to the two facets implies respective deficiencies at least \(F_r(n-1)\) and \(F_{s-r}(n-1)\). Their sum is

$$
F_r(n-1)+F_{s-r}(n-1)
= F_s(n)+(r-1)(s-r-1)\ge F_s(n),
$$

contrary to the prescribed deficiency. For uniqueness, if two saturated forests covered all but at most \(s-1\) vertices of \(S\), the one-sided difference between them would be at most \(t+2(s-1)<2^{n-4}\), forcing equality.

For the numerical inequalities used above,

$$
2R_{s-1}(n-1)-R_s(n)=(s-2)\Bigl(n-\frac{s+11}{2}\Bigr)-1\ge-1 .
$$

At \(n=s+6\) the intersection error is at most \((s^2+11s-16)/4<2^s\) for \(s\ge2\): it holds at \(s=2,3\), and the polynomial grows by less than a factor of two thereafter. Keeping \(s\) fixed, each unit increment of \(n\) adds \(s/2\) to this bound and doubles the right-hand side. This proves the required strict inequality. The uniqueness inequality follows from the stronger numerical estimate in the matching construction below. For the sharper case \(s=2,n=7\), the lighter facets have deficiency at most one and the intersection error at most one, below the one-sided distance two of \(Q_5\). The uniqueness and sharpness inequalities there read \(5<8\) and \(7<8\), respectively.

## A matching construction at the first failure

Let \(A\) select the vertices of even parity on all coordinates except coordinate 1. Its induced graph is a matching parallel to the first axis. Choose \(s\) outsiders \(y_i=e_i\) on distinct coordinates other than 1, and choose two further distinct coordinates \(a,b\) outside those already used. For each \(y_i\) keep its two neighbours \(y_i+e_a,y_i+e_b\) in \(A\); delete its other \(n-3\) neighbours in \(A\). Add all \(s\) outsiders. Every deleted neighbourhood contains zero, and each unordered pair of outsiders shares one further deleted neighbour \(y_i+y_j\). There are no other repeated deletions. Thus the number of removed vertices is

$$
D=s(n-3)-(s-1)-\binom{s}{2}=F_s(n)+s.
$$

The retained neighbours of the outsiders belong to \(2s\) distinct matching edges and the outsiders are pairwise non-adjacent. Each joins two edges into a path of order five; all remaining components are matching edges or isolated vertices. The resulting forest has deficiency \(D-s=F_s(n)\). Any saturated \(B\) covering all but \(s-1\) vertices of it would satisfy

$$
|A\setminus B|\le D+s-1=R_s(n)+2s<2^{n-4}.
$$

The strict inequality holds in the stated range, for example at \(n=s+6\) it is \(s(s+7)/2<4\cdot2^s\) and becomes stronger with each increment of \(n\). Thus \(B=A\), which omits all \(s\) added vertices. No admissible \(B\) exists.
