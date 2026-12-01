# An upper bound for completions through bridge 48

Fix the ordered 81-vertex middle at placement 88, with 48 between 49 and 304. All additional vertices lie on its two tails. An additional vertex may touch the middle only at one free end. Removing vertices that violate this condition and retaining the components reachable from the two ends leaves 189 possible sites. Write $x_v=1$ for a selected site and $x_v=0$ otherwise. The length in edges is $80+\sum_v x_v$.

## Valid inequalities

* **Degree.** Let $p_v$ count the mandatory neighbours of $v$, and let $J$ be any set of its optional neighbours. For optional $v$,

  $$
  (|J|+p_v-2)x_v+\sum_{u\in J}x_u\le |J|.
  $$

  When $x_v=1$, the bound follows from degree at most two. When $x_v=0$, each summand is at most one. For mandatory $v$, the bound is $\sum_{u\in J}x_u\le2-p_v$.
* **Parity.** The numbers of vertices of the two cube colours differ by at most one along an induced path. Subtract the mandatory counts from both signed versions of this inequality.
* **Face occupancy.** The intersection of a snake with a face induces a disjoint union of paths, allowing isolated vertices. On a four-dimensional face, enumerate the optional subsets with this property together with all mandatory vertices on the face. Their largest cardinality bounds the number of selected optional vertices there. Bounds from intersecting faces can both appear in one certificate.
* **Weighted face occupancy.** Give nonnegative integer weights to a specified set of optional vertices on a five- or six-dimensional face. The sum of selected weights is at most the largest weight attained by a union of paths containing all the mandatory vertices of that face. Removing all unweighted optional vertices preserves that property. The independent verifier adds sites in descending weight order, rejecting a choice if it creates degree three or closes a cycle. The numerical search chooses weights by separating fractional solutions from the convex hull of local selections.
* **Forest inequalities.** For a supplied set $F$ of cube edges between optional sites, write $U$ for its incident vertices. An edge $uv$ has selection indicator at least $x_u+x_v-1$. The forest induced by the middle together with the selected part of $U$ has at most its number of vertices minus one edges. Subtracting the 80 mandatory edges gives

  $$
  \sum_{v\in U}(\deg_F(v)+p_v-1)x_v\le |F|.
  $$

  Applying the same edge count to $U$ alone gives $\sum_{v\in U}(\deg_F(v)-1)x_v+x_r\le |F|$ for any $r\in U$. If $x_r=1$, the selected subgraph is nonempty and loses at least one edge from the vertex count.

The optimiser can additionally use the earlier 192-edge exclusions and the bound on overlap with the labelled 190-edge donor. The verifier reports whether a positive multiplier uses one of these earlier results. [Round 296](../../296-escaping-inherited-prefixes/README.md)

## Exact certificates

For a row $a_j\cdot x\le b_j$, take a nonnegative integer multiplier $w_j$. Let $D>0$ be the common denominator and $h_v=\sum_j w_ja_{jv}$. Since $0\le x_v\le1$,

$$
D\sum_v x_v\le \sum_j w_jb_j+\sum_v\max(0,D-h_v).
$$

The verifier reconstructs each row and computes the right-hand side using integers. Divide by $D$, round down and add 80 to obtain the edge bound. An upper bound of at least 191 certified under the hypothesis of at least 192 edges also bounds all completions.

The weighted-face certificate gives at most **205 edges** for this middle. Its 122 degree inequalities, ten four-face inequalities, one parity inequality and 41 weighted-face inequalities give a weighted cost of 127,705,777. The residual singleton bounds contribute another 3,809,693. With $D=1{,}048{,}576$, the two tails therefore contain at most $\lfloor131{,}515{,}470/D\rfloor=125$ additional vertices. This certificate uses no threshold-specific exclusions. [Weighted-face certificate](bound-support.json) · [Independent verifier](verify.py) · [Larger-face separation](supports.py)

The earlier disjoint four-face partition gave 216 edges. Combining overlapping four-face, degree and parity inequalities already lowers this to 206. [First certificate](bound.json) · [Refined certificate](bound-refined.json) · [Numerical search](optimise.py)
