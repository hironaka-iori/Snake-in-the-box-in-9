# Reconstructing a coordinate face from its boundary

Let \(B\) be a coordinate \(k\)-face of \(Q_d\), obtained by fixing \(d-k\) coordinates. Prescribe exactly the occupied vertices \(H\subseteq V(Q_d)\setminus B\) outside the face. A completion is a set \(S\subseteq B\) for which \(H\cup S\) induces a nonempty path. The number of edges in the completion is \(|H|+|S|-1\). This question allows both global endpoints and the order of the path to change.

If the graph induced by \(H\) contains a cycle or has a vertex of degree at least three, it admits no completion. Hence assume that its connected components are paths, possibly singletons. Each outside vertex has at most one neighbour in \(B\). Such a neighbour exists precisely when exactly one of its fixed coordinates disagrees with the defining values of \(B\). Correcting that coordinate gives its neighbour.

## The boundary data

Identify \(B\) with a labelled \(Q_k\) by retaining its free coordinates. Record the following data.

1. Mark the set \(F\subseteq B\) of neighbours of degree-two vertices of \(H\). Their two incident path edges already lie in \(H\), so no completion can select a vertex of \(F\).
2. For each component with at least two vertices, record an unordered pair of entries, one for each of its two endpoints. An entry is the label of the endpoint's neighbour in \(B\), or \(\bot\) if it has none. For a singleton component record a single entry using the same rule. Each occurrence of a label is retained, even when the same label occurs twice in one pair or occurs in different components.
3. Keep \(|H|\) for computing the length. Interior orders and individual component sizes can be recovered from the original placement if an explicit path is required.

An endpoint entry carrying a label in \(F\) may be replaced by \(\bot\), since all completions omit that label. Either convention gives the same answers when used consistently.

## Criterion

Given \(S\subseteq B\), construct a multigraph \(K(S)\). Give it a vertex for each component of \(H\) and one for each vertex of \(S\). Retain the cube edges induced by \(S\). For each occurrence of a label \(x\in S\) in a component's entries, add one edge from that component to \(x\).

**Theorem.** The set \(S\) is a completion if and only if \(S\cap F=\varnothing\) and \(K(S)\) is a nonempty path as a multigraph. Equivalently, \(K(S)\) must be nonempty, connected and acyclic, and every vertex must have degree at most two. A single vertex with no edge qualifies.

**Proof.** Suppose \(S\cap F=\varnothing\). The edges of the induced graph on \(H\cup S\) are exactly the internal edges of the components of \(H\), the edges induced by \(S\), and the recorded edges between them. The claim about outside neighbours accounts for every edge of the last kind.

Contract all internal edges of the components of \(H\). This produces \(K(S)\) with the same number of connected components. Each contracted edge deletes one vertex and one edge. Consequently the cycle rank \(|E|-|V|+c\), where \(c\) is the number of connected components, is preserved. A graph has cycle rank zero exactly when it is a forest. This argument includes parallel edges created by contraction.

The degree of a vertex of \(S\) is unchanged by contraction because the multigraph retains multiplicities. In \(H\), an internal vertex keeps its two edges, an endpoint has its internal edge and at most one edge to \(S\), and a singleton has at most one edge to \(S\). The vertex representing a component in \(K(S)\) has degree at most two, since the component has at most two entries. Nonemptiness is preserved as well. These facts prove both implications. If \(S\) meets \(F\), the occupied neighbour of some internal vertex would give that vertex degree at least three. \(\square\)

## Transfer between placements

Suppose that another pair \((H',B')\) has the same boundary data up to a cube isometry \(\phi:B\to B'\) and a bijection of the components. Here agreement means \(\phi(F)=F'\) and equality of the multisets of component entries, including the distinction between a singleton's one entry and an endpoint pair. The values \(|H|\) and \(|H'|\) may differ.

**Corollary.** The map \(S\mapsto\phi(S)\) is a bijection of the completions. Every corresponding path in the second placement has \(|H'|-|H|\) more edges than the first.

**Proof.** The component bijection and \(\phi\) together identify \(K(S)\) with \(K'(\phi(S))\), preserving every incidence and its multiplicity. Apply the theorem and use \(\phi^{-1}\) for the inverse. The difference in total lengths follows from \(|\phi(S)|=|S|\). \(\square\)

In particular an exclusion at length \(L\) or above transfers at length \(L+|H'|-|H|\) or above. For a common absolute target \(T\), the required number of vertices inside the face is \(T+1-|H|\). It suffices to maximise \(|S|\) once for a class of boundary data, or to carry over decisions at the appropriate thresholds.

For comparisons of occupied sets one may further erase the \(\bot\) entries and omit the singleton flag. Keep one multiset of usable labels for each component, including the empty multisets with their multiplicity. The resulting multigraph is identical for every \(S\), so the criterion and the length shift still hold with this reduced description. Individual component lengths remain relevant when expanding a transferred path in the original cube.

An explicit transferred snake is obtained by selecting \(H'\cup\phi(S)\) and listing the vertices successively from a global endpoint. With the endpoints of matching outside components identified, an oriented trace can also be lifted by traversing the corresponding component of \(H'\) in place of the component of \(H\). The edges within that component follow its recorded outside path.

## Degenerate boundary data

- The two endpoints of one component can have the same labelled neighbour \(x\). In \(Q_3\), take \(B=\{000,001\}\) and the outside path \(100,110,010\). Both endpoints meet \(000\). Selecting this vertex creates two parallel edges in \(K(S)\), and the four original vertices induce a square. If a label occurs on several distinct components, all incidences contribute to its degree.
- A component whose entries all lack usable labels remains an isolated vertex of \(K(S)\) for every choice of \(S\). A completion is possible in that circumstance precisely when this is the only outside component and \(S\) is empty.
- If \(S=\varnothing\), there is a completion precisely when \(H\) has one component. If \(H=\varnothing\), the criterion reduces to \(Q_k[S]\) being a nonempty induced path. If both are empty there is no snake.

## Relation to earlier results

The TRiEDGE theorem considers the two complementary coordinate facets of \(Q_9\). It contracts the components on both sides and retains one edge per crossing. For a mutable facet, contracting the components induced by \(S\) in the graph above recovers that description, with its requirement that crossings attach at permissible endpoints. The boundary criterion fixes the outside occupation, allows any codimension and states which information can be transferred between different outside placements. [TRiEDGE theorem, Section 1.3 of the paper](../../paper/snake9_research.tex)

The two-coordinate history theorem prescribes the indexed base words of an ordered path and describes the switches available to its remaining coordinate pair. Here the input is an occupied set outside a face. The order and the number of selected vertices inside the face can vary. [Two-coordinate history classification](../205-slice-certification/MATHEMATICAL_NOTE.md)
