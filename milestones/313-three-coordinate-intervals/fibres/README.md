# Six occupied six-dimensional fibres in the nine-cube

**Every snake in $Q_9$ of at least 188 edges uses at least seven of the eight labels on every choice of three coordinate axes.** With at most six labels, the upper bound is 188 vertices, or 187 edges. More generally, if a nontrivial snake occupies $m$ fibres of dimension $k\ge5$, it contains at most $m2^{k-1}-1$ vertices. For a 191-edge snake the general inequality forces all four labels on every pair of axes, at least seven labels on every triple, and at least thirteen on every quadruple.

Each fibre of an induced path is an induced linear forest. Its order is at most $2^{k-1}$. Suppose every occupied fibre attains that bound. By the six-class classification, its edges have even multiplicity on every internal axis. For two adjacent occupied fibres, their union is itself a saturated linear forest in a $(k+1)$-face. Consequently their number of mutual edges is even. Summing separately in every direction shows that all transition multiplicities in the snake are even. Its endpoints would coincide, contradicting distinctness. [Saturated forest classification](../../308-rebuilding-two-arms/theory/README.md)

## One vertex below six-fibre saturation

At most five occupied $Q_6$ fibres give at most 160 vertices before imposing connectivity. Six occupied fibres give at most 191 vertices by the preceding argument. If 191 vertices are selected, five fibres contain 32 and one contains 31. The latter has a unique completion by one vertex to a saturated $Q_6$ linear forest. Each adjacent pair involving that fibre is a 63-vertex $Q_7$ linear forest, also uniquely completable. Its full $Q_6$ half cannot receive an extra vertex. Its deficient half must therefore receive the same vertex as in its unique $Q_6$ completion. This produces six full masks with every adjacent pair a saturated $Q_7$ linear forest. The selected path must lie in one connected component of their union. The same argument applies to 190 selected vertices when two distinct, nonadjacent fibres each lack one. [Unique single-deficit completion](../../308-rebuilding-two-arms/defect/README.md)

## Compatible full masks

Two six-bit masks here mean sets of vertices in $Q_6$, each stored as a 64-bit integer. Enumerating the six previously classified orbits gives 4,454 labelled full masks. Splitting all 9,424 labelled saturated $Q_7$ masks along the seventh bit gives exactly the ordered pairs which may occupy neighbouring fibres. Their intersection contains exactly the six-bit labels of the crossing edges.

The two missing $Q_3$ labels can be placed at $0$ and $2^d-1$, where their Hamming distance $d$ is 1, 2 or 3. Fix the first remaining label and let its full mask range over six representatives under the same cube isometry on every fibre. In a stack containing a connected subset meeting all six fibres, the projection edges with nonempty mask intersection must connect the six labels. Enumerate each spanning tree of the six-label support. Extend its root one label at a time through all compatible neighbours with nonempty intersection, checking all other adjacent assigned pairs against the full table. To count an assignment once, retain the tree obtained from its actual crossing edges by breadth-first search in increasing label order. Residual symmetries of the chosen root may give distinct counted assignments.

If an internal axis carries no edge in any of the six masks, no connecting edge of the stack changes it. A connected component then stays in one of the two fixed-coordinate halves. Each full six-dimensional mask has exactly 16 vertices in that half: both halves have at most 16 and together contain 32. Thus every such component contains at most 96 vertices. For assignments using all six internal axes, contract the path components within each fibre and join them wherever neighbouring masks share a label, retaining their vertex counts.

| Distance between omitted labels | Assignments with connected projection | Assignments using all six internal axes | Greatest order of a connected component |
|---:|---:|---:|---:|
| 1 | 15,107,214 | 207,840 | 186 |
| 2 | 23,911,158 | 591,264 | 182 |
| 3 | 30,807,474 | 621,024 | 184 |

The three maxima exceed 96, so they are exact for the specified compatible stacks. The union of all six completed masks can have vertices of degree greater than two. The table bounds every connected subset of that union, which suffices for the 191-vertex exclusion. A stack whose crossing projection is disconnected cannot contain a path meeting all six occupied labels. Representative masks attaining each maximum are saved in increasing order of the six occupied labels. An independent traversal using the nine cube neighbours at each site confirmed the three component orders. [Exact census and attaining masks](six-stacks.json) · [Literal component orders](attainers.json) · [Enumeration of compatibility tables](stacks.py) · [Spanning-tree search and component contraction](Stacks.cs)

When $d=1$ or $d=2$ the omitted labels have a common bit. The corresponding eight-dimensional facet on that side meets just two of the occupied $Q_6$ fibres, containing at most 64 vertices. The opposite $Q_8$ facet contains at most 121 vertices by the path-intersection bound. Consequently any snake of either support type contains at most 185 vertices, independently of the completion argument. [Eight-dimensional facet bound](../../311-changing-a-parity-class/theory/README.md)

## Excluding 190 and 189 vertices on the hexagon

For omitted antipodal labels, the six occupied labels induce a cycle of length six. Write $r_i=32-|S_i|$ for the deficiency in its $i$th fibre. Two facts control the six missing-site patterns. A $Q_7$ linear forest of deficiency at most two is contained in a saturated $Q_7$ template. At deficiency three it has at most one site outside a saturated template. Distinct saturated $Q_6$ templates $U,V$ have $|U\setminus V|\ge4$. [Completion thresholds and separation](../../309-rebuilding-the-missing-face/theory/README.md) · [One-outlier theorem](../../309-rebuilding-the-missing-face/theory/outliers.md)

If every adjacent sum $r_i+r_{i+1}$ is at most two, choose a saturated completion of each adjacent pair. Two completions sharing a fibre restrict on it to saturated $Q_6$ masks containing the same set of at least 30 vertices. Their one-sided difference is at most two, hence they agree. This gives a compatible full stack. Its maximum component has 184 vertices, so it cannot contain a path on 189 or 190 vertices. The argument covers every pattern of total deficiency two, and every pattern of total deficiency three having no adjacent sum above two.

For total deficiency three with adjacent deficiencies two and one, each deficient fibre also meets a full neighbour on the other side. Complete those pairs and denote the resulting deficient-fibre templates by $U,V$. For the 61-vertex pair formed by the two deficient fibres, the one-outlier theorem gives a full $Q_7$ template with slices $U',V'$. The sets $U,U'$ contain in common at least $32-2-1=29$ actual sites, and $V,V'$ at least $32-1-1=30$. The one-sided differences are therefore at most three and two. Separation forces $U=U'$ and $V=V'$. The exceptional adjacent pair fits the same stack as all the others. The only remaining pattern places the entire deficiency of three in a single fibre.

## Five consecutive full fibres are impossible

This exclusion holds regardless of the occupancy of the sixth fibre. Denote five successive full masks by $A_0,\ldots,A_4$. For a middle mask $A_j$, $1\le j\le3$, write $c_j$ for its component count and $h_-,h_+$ for its numbers of edges to the two neighbouring fibres. There are no other occupied neighbouring labels. Since $A_j$ is a forest of order 32, it has $32-c_j$ internal edges. The number of endpoints of the entire snake in this fibre is therefore $2c_j-h_--h_+$. The possible $c_j$ are $8,12,16,32$. Each crossing count is a coordinate count of a saturated $Q_7$ forest, hence a multiple of eight. The endpoint count is a multiple of eight between zero and two. It is zero. Every selected site in each middle fibre must consequently have degree two across the five-fibre chain.

To enumerate such chains, fix $A_0$ to one of six orbit representatives and choose $A_1$ from its compatibility list. For a middle mask $B$ with preceding mask $A$, let $Z,O,T$ be its sites of internal degrees zero, one and two. The next mask $C$ must satisfy

$$
Z\subseteq A,\qquad T\cap A=\varnothing,\qquad
C\cap B=Z\cup(O\setminus A).
$$

These are the three internal-degree cases for a site of $B$ to have total degree two. Applying them successively at $A_1,A_2,A_3$ gives thirteen five-mask chains. All thirteen are induced linear forests. At either end fibre, every site already of degree two forbids its matching site in the sixth fibre. A site of degree zero forces its matching site to be present and then becomes a global endpoint. A degree-one site whose matching site is forbidden must be a global endpoint. Counting these forced endpoints across both ends allows just one chain.

Its five masks are identical. At any of their common sites the two neighbours along the cycle already give degree two in a middle fibre. Hence the common mask is independent and, having 32 sites, consists of one parity of $Q_6$. The five fibres therefore contain 32 separate paths, one per selected six-bit label. Selecting that label in the sixth fibre closes its path into a six-cycle. Omitting it leaves that five-vertex path disconnected from every other column. Neither choice admits a snake using the five full fibres. This settles the concentrated deficiency-three case and completes the 187-edge upper bound for all six-label supports. [Five-fibre enumeration](five.py) · [Counts after each condition](five-full.json) · [Sole remaining template chain](five-survivors.json)
