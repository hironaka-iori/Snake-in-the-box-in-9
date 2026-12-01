# Crossing matchings for two facet forests

Split \(Q_d\) into two labelled copies of \(Q_{d-1}\), and let \(A_0,A_1\) be the occupied label sets in the two facets. Every label in \(C=A_0\cap A_1\) gives one crossing edge. Suppose \(c=|C|>0\). The TRiEDGE theorem contracts both facet forests and checks their crossing multigraph. The equivalent criterion below records the order of the crossing edges by a pair of matchings on \(C\). [TRiEDGE theorem, Section 1.3](../../../paper/snake9_research.tex)

Require each induced facet graph \(Q_{d-1}[A_i]\) to be a union of paths, including singletons. Every component must meet \(C\), and each site in \(C\) must have degree at most one within its facet. Consequently a component meets \(C\) once or twice. For each component meeting it twice, put an edge between its two distinct crossing labels in \(M_i\). These edges form a matching. A component meeting \(C\) once leaves its crossing label unmatched in \(M_i\). This includes a singleton: its one label supplies one crossing. Write \(U_i\) for the unmatched labels.

**Criterion.** Under the stated requirements, the occupied set induces a snake exactly when

\[
|U_0|+|U_1|=2
\quad\text{and}\quad
M_0\uplus M_1\text{ has no alternating cycle}.
\]

The union is a two-coloured multigraph on all of \(C\). An edge present in both matchings makes a two-edge alternating cycle. Isolated labels remain vertices.

**Proof.** Contract the crossing edges of the full graph. A facet component joining two crossings can then be shortened to its matching edge. A component meeting only one crossing supplies a terminal segment there, possibly of zero length after contraction. Thus the full graph is connected and acyclic exactly when the union of the matchings is connected and acyclic. All degrees in the original graph are at most two. In the union, degree is at most two and incident edges have distinct colours. Each path component, including an isolated vertex, contributes two unmatched incidences; each alternating cycle contributes zero. Two unmatched incidences give exactly one path component. The cycle condition excludes all other components. The uncontracted graph is consequently a path. The reverse implication follows by reading the crossings along a snake. \(\square\)

For \(c=1\) the matching union has one isolated vertex, and the two terminal facet segments meet across its crossing. For \(c=0\) a nonempty snake lies entirely in one facet, and that occupied set must induce one path. A disconnected cycle cannot be detected by the unmatched count alone. For example, \(M_0=\{ab,cd\}\) and \(M_1=\{ab\}\) give two unmatched incidences at \(c,d\) and a separate alternating cycle on \(a,b\).

## Generating the crossing orders

Take an ordering \(x_1,\ldots,x_c\) of \(C\) and choose the facet of the starting endpoint. Match \(x_1x_2,x_3x_4,\ldots\) in the opposite facet, and \(x_2x_3,x_4x_5,\ldots\) in the starting facet. This generates every admissible pair of abstract matchings exactly twice, once per oriented traversal. The statement includes \(c=1\), when either starting facet gives the same pair. Thus a fixed labelled set \(C\) has exactly \(c!\) admissible matching pairs before imposing cube geometry.

If \(M_0\) is already fixed, the number of possible \(M_1\) is

| Crossing count | Unmatched labels in \(M_0\) | Number of \(M_1\) |
|---|---:|---:|
| \(2k+1\) | 1 | \(2^k k!\) |
| \(2k\), \(k\ge1\) | 0 | \(2^{k-1}k!\) |
| \(2k\), \(k\ge1\) | 2 | \(2^{k-1}(k-1)!\) |

All other counts give zero. In the odd case orient the traversal from the unique label unmatched in \(M_0\). Order and orient its \(k\) matched edges. In the second row, order and orient all \(k\) edges and identify a traversal with its reversal. In the last row, start at one designated unmatched label, end at the other, and order and orient the \(k-1\) intervening matched edges.

For an exact construction, realise each matching edge by one induced facet component joining its two assigned sites. Realise each unmatched label by a terminal component. Components within a facet must be vertex-disjoint with no edge between distinct components. The occupied labels outside \(C\) in opposite facets must be disjoint to ensure the chosen list includes every crossing. With these conditions a realised matching pair supplies exactly one labelled occupied path. In particular \(C\) is independent in \(Q_{d-1}\): adjacent crossing labels would occupy all four vertices of a square.

## Choosing contacts when one facet is fixed

Suppose the fixed facet has \(s\) singleton components and \(t\) longer components. Let \(h=|U_0|\). Each singleton must cross. Each longer component must use both endpoints for crossings, or use just one and contain a terminal segment. Omitting both endpoints would disconnect that component. Before considering the geometry of the opposite facet, the exact number of choices of \(C\) at a given \(h\) is

\[
2^{h-s}\binom{t}{h-s},
\qquad s\le h\le\min(2,s+t).
\]

Indeed one selects the \(h-s\) longer components contributing terminal segments and chooses which endpoint crosses on each. The crossing count is \(c=2(s+t)-h\). The contact selection already determines \(M_0\). Screening its crossings for adjacency and generating \(M_1\) from the table removes disconnected matching patterns before any opposite-facet paths are constructed.
