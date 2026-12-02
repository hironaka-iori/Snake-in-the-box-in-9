# How many hidden coordinates does an ordered trace require?

A visible trace is a nonempty ordered list \(v_0,\ldots,v_L\) in \(Q_d\), with successive entries equal or adjacent. A lift with \(k\) hidden coordinates chooses \(z_t\in Q_k\) so that \((v_t,z_t)_{0\le t\le L}\) is an induced path in \(Q_{d+k}\). At a visible step \(z_t\) must stay fixed. At a visible pause it must take one cube step. A visible block is the portion traversed at one fixed hidden time, between successive pauses. Blocks include their endpoints.

## Every graph gives an exact minimum dimension

**Theorem.** From any finite simple graph \(G\) on \(N\ge2\) vertices one can construct, in polynomial time, a visible trace whose minimum number of hidden coordinates for an induced lift is

$$
1+\lceil\log_2\chi(G)\rceil .
$$

All visible blocks are induced paths. Every visible vertex is visited at most twice, counting a pause at a joining site as two visits. Every visible vector in the direct construction has Hamming weight one or two.

**Construction.** Order the graph vertices \(1,\ldots,N\). Give each edge \(ij\) a distinct marker \(x_{ij}=x_{ji}\). For vertex \(i\) make a path of abstract markers from a new start \(s_i\) to a new finish \(t_i\), passing once through the marker of each incident edge in any order. Each marker path is simple. The paths for \(i,j\) intersect exactly in \(x_{ij}\) if \(ij\) is an edge, and are disjoint otherwise. Distinct paths share no marker edge since they have at most one marker in common.

Choose an even integer \(\ell\ge1+\lceil\log_2 N\rceil\). Join \(t_i\) to \(s_{i+1}\) by a path of \(\ell-1\) marker edges with fresh internal markers. Each of these edges is a separate connector block. The original \(N\) marker paths are called vertex blocks. Between consecutive blocks, insert one visible pause at their shared endpoint. Thus consecutive vertex blocks have exactly \(\ell\) hidden steps between their hidden states.

Embed the marker network after subdividing every edge once. Use one visible coordinate per marker \(u\), represent it by the unit vector \(e_u\), and replace every marker edge \(uv\) with the visible path \(e_u,e_u+e_v,e_v\). This is an induced embedding of the subdivided graph. Distinct singletons have distance two, distinct pairs have distance at least two, and a singleton is adjacent to a pair precisely when it is a member. Size and construction time are polynomial in \(|V(G)|+|E(G)|\), including when the visible vectors are written explicitly. The visible dimension in this direct construction is the number of markers.

**Proof of the lower bound.** Translate all hidden vectors so that the first vertex block has even hidden parity. Every vertex block has even hidden parity since \(\ell\) is even. Its hidden state is constant along the block. If \(ij\in E(G)\), the same visible marker occurs in blocks \(i,j\) at nonconsecutive positions. Their hidden states must be distinct, giving a proper colouring of \(G\) by the \(2^{k-1}\) even vertices of \(Q_k\). There are hidden steps, so \(k\ge1\).

**Proof of attainment.** Set \(k=1+\lceil\log_2\chi(G)\rceil\le\ell\) and inject the colours of a proper colouring into the even vertices of \(Q_k\). Prescribe the corresponding hidden state on each vertex block. Join consecutive assigned states by any \(\ell\)-step walk in \(Q_k\). Their distance is even and at most \(\ell\). Take a shortest path, padding it by traversing an edge forward and back as often as necessary. Use its intermediate hidden states on the connector blocks. This gives unit full-cube steps. The hidden walk alone is allowed to backtrack.

Within one block the visible path is induced. Two consecutive blocks have distinct adjacent hidden states and exactly one common visible site, giving precisely the intended joining edge. For two nonconsecutive blocks, a visible intersection or adjacency can arise only when two vertex blocks meet at a graph-edge marker. Indeed every visible adjacency is a singleton incident with a subdividing pair, and this requires a shared abstract marker between the two blocks. The two corresponding hidden states have even parity and are distinct, so they are at distance at least two. All remaining pairs in different nonconsecutive blocks already have visible distance at least two. These cases prove that the lift is induced.

**Decision consequence.** With exactly \(k\) available hidden coordinates, fixed-trace liftability is NP-complete for every fixed \(k\ge3\). To see hardness, reduce proper \(q\)-colourability with \(q=2^{k-1}\); extra coordinates can always be left unused. For \(q>3\), adjoining a clique of \(q-3\) vertices adjacent to all of a 3-colourability input gives the requisite fixed-\(q\) hardness. An ordered hidden vertex list is a polynomial certificate. With no hidden coordinates, check the trace directly. With one, the initial bit determines every hidden step. With two, the parity class determines a pair of hidden vertices at each position. Relative to any one walk realising consecutive steps, the two possibilities differ by flipping both hidden bits. Every pair of positions prescribes equality, inequality, no constraint or an impossibility. A signed-graph traversal decides consistency in polynomial time. [Garey, Johnson and Stockmeyer on graph 3-colourability](https://doi.org/10.1016/0304-3975(76)90059-1) · [Two-coordinate signed reconstruction](../../312-lifting-a-donor-interval/theory/README.md)

The three-coordinate colouring criterion already gives a reduction *from* traces *to* four-colourability and an exact colouring count. The construction here supplies the reverse reduction, shows that the minimum hidden dimension can encode the chromatic number, and explains why the three-coordinate model can contain unrestricted four-colouring constraints. These are worst-case statements with varying visible dimension. They give no numerical upper or lower bound for the nine-dimensional snake. [Earlier four-colour criterion](../../306-joining-interior-segments/colour/README.md) · [Related circuit-code constructions by omitting transition symbols](https://www.kroening.com/papers/isita2008.pdf)

## NP-completeness with a single chord between the endpoints

**Theorem.** Fix \(k\ge3\). The input may supply an ordered list of all vertices of an induced cube cycle in cyclic order and specify which \(k\) coordinates may be redrawn. Determining whether redrawing them gives an induced **path** of the same length and chronology is NP-complete. The input considered as an open walk already has distinct vertices and exactly one defective nonconsecutive pair, its endpoints. For zero, one or two hidden coordinates the polynomial algorithms above still apply.

**One distinguished graph edge.** Fix \(q=2^{k-1}\). It is NP-hard to decide whether a graph \(G\) is \(q\)-colourable even when given an edge \(uv\) and an explicit \(q\)-colouring of \(G-uv\) assigning the same colour to \(u,v\). Here is the reduction, including how to produce the promised colouring. Start with a 3-CNF formula, add a truth variable \(z\), and for each original clause on literals \(a,b,c\) require the five truth values \(z,a,b,c,\mathrm F\) to be nonconstant. This expresses \(z\lor a\lor b\lor c\). Split any long nonconstant constraint by the equivalence

$$
 \operatorname{NAE}(a,b,c,\ldots)
 \ \Longleftrightarrow\
 \exists w\;[\operatorname{NAE}(a,b,w)\land
                    \operatorname{NAE}(\neg w,c,\ldots)].
$$

When \(a=b\), choose \(w=\neg a\); the second constraint then tests nonconstancy of the original list. When \(a\ne b\), the first constraint holds whichever \(w\) is chosen, and one choice satisfies the remaining list. Splitting twice reduces each length-five constraint to three constraints on triples.

Make the proper-colouring gadget with a triangle of anchors \(\mathrm T,\mathrm F,\mathrm B\). For each Boolean variable, make two adjacent literal vertices joined to \(\mathrm B\), so that they occupy the colours of \(\mathrm T,\mathrm F\) in opposite orders. For each triple construct another triangle, joining its three vertices respectively to the three inputs of the triple. If all three inputs coincide in colour, only two colours remain for its triangle, which is impossible. Otherwise both input colours occur, and one can assign the forbidden colours to two triangle vertices whose own inputs have the opposite colours, leaving the third vertex colour \(\mathrm B\). Thus every valid truth assignment extends, by examining at most six permutations per triangle. With \(z=\mathrm T\) the gated constraints hold for any given assignment of the original variables and their auxiliaries can be found separately per clause. This gives the promised explicit colouring. Add precisely the distinguished edge \(z\mathrm T\). It forces \(z=\mathrm F\), so the full graph is three-colourable exactly when the original formula is satisfiable. To reach \(q>3\), join the old graph to a clique of \(q-3\) fresh vertices. The distinguished edge and supplied colouring retain their required properties. This proof uses the usual NP-completeness of 3-SAT. [Garey, Johnson and Stockmeyer](https://doi.org/10.1016/0304-3975(76)90059-1)

**One distinguished cube chord.** Apply the marker construction to \(G-uv\), ordering \(u\) first and \(v\) last. Choose an even \(\ell\ge k\). Let \(s\) be the first private start marker and \(t\) the final private finish marker. Append one visible step from the final singleton \(e_t\) to \(e_t+e_s\), without another pause. This last vertex is adjacent only to \(e_t\) and \(e_s\) among all visible sites, and both singleton markers occur only once. There is no marker edge \(st\) in the old network. Thus in addition to the earlier constraints, a lift needs precisely that the hidden states of the first and last vertex blocks differ. This enforces the distinguished graph edge.

Lift the old trace using its supplied colouring of \(G-uv\). The construction already produces every hidden state in polynomial time. The appended half-edge now creates exactly one chord in the open walk, from its first to its last vertex, since these two block colours coincide. In particular this walk is injective and closing that chord makes an induced cycle. Conversely, opening the cycle to an induced path by redrawing the hidden coordinates is equivalent to properly colouring all of \(G\). The final one-edge argument also works if each marker edge is embedded by a longer route in an induced subdivision: include the new marker edge \(ts\) in the embedding, follow it from \(t\) to its penultimate vertex, and stop one edge before \(s\).

The promise concerns the number of defects in an explicitly supplied realisation; it even specifies their positions. The successful redrawing may change arbitrarily many positions, while the projection and its chronology remain fixed. Consequently bounding the *number of defects alone* does not remove worst-case hardness for three hidden axes.

### The same hardness for an actual two-edge interval lift

**Theorem.** For each fixed \(k\ge3\), deciding an induced reconstruction remains NP-complete if the input is a specified one-coordinate interval lift of a supplied **induced donor**, the insertion coordinate is visible, and the resulting walk has exactly one chord. In this construction the chord runs from the first vertex to the third-last. Both inserted transitions are in the same visible coordinate, and the donor uses that coordinate exactly once inside the interval. The counting reduction below applies to this input class as well.

Take the preceding coil order, writing \(s\) for its first visible site and \(z\) for its last. In the initial vertex block, before visiting any shared edge marker, add two new private markers \(A,B\), in that order. They are distinct singleton sites, at visible distance two. In a compressed induced subdivision, use distinct nonadjacent internal locations along this private initial path, lengthening it by fresh markers if needed. All intended contacts with other blocks occur away from this private portion. Append one step from \(z\) in a fresh visible dimension to a new final site \(C\); it occurs only once, and no previous vertex besides \(z\) can be adjacent to it. The latter assertion follows since \(z\) was a unique visible site. Along this tail the hidden label is fixed.

Introduce a second fresh **visible** coordinate \(e\), initially zero. Make the donor \(D\) by inserting one \(e\)-step at \(B\). The only faulty pair of the supplied old walk, the first site and \(z\), now differs also on \(e\). It therefore has full distance two. Inserting a step at one unique site creates no other conflict: crossing the new \(e\)-layers requires equality of the entire old site, and \(B\) was unique. Each of the two pieces within a layer was induced. The donor is an induced path.

Take the ordinary interval lift of \(D\) in coordinate \(e\) from \(A\) to \(C\), which is its final vertex. The resulting walk \(W\) has three \(e\)-steps, at \(A,B,C\). The \(e\)-bit is one between \(A,B\), zero between \(B,C\), and one at the new endpoint following \(C\). All shared markers and both ends of the original chord have \(e=0\). Inserting steps at these three sites preserves the originally valid geometry. Each base site being doubled is unique, and no two are adjacent. For an original consecutive pair with one doubled site the unchanged neighbour is adjacent to just the copy in its \(e\)-layer. For every originally separated pair the full distance can only increase; the sole old chord remains, since its two vertices have \(e=0\). Thus \(W\) is injective with exactly the required chord. Here the old final site \(z\) is followed by the two copies of \(C\), so the two chord endpoints are nonconsecutive even after adding the new tail.

Visible moves leave the hidden label constant. The added prefix, tail and the \(e\)-steps thus have no further free hidden choices. Conversely, the common edge markers still record every edge of \(G-uv\) in one \(e\)-layer, and the distinguished pair still prescribes the missing inequality. Every lift of \(W\) yields a proper colouring. Each proper colouring and choice of separator walks yields exactly one lift by the same inducedness argument. This proves the restricted decision claim and preserves the counting formulas. In the marker network the added private prefix has degree at most two. Both fresh visible axes cost only two dimensions beyond its subdivision embedding.

### Permitting a fixed number of completely free positions

For any fixed \(r\ge0\) and \(k\ge3\), existence is still NP-complete with \(r\) arbitrary free positions on a two-edge interval lift with exactly \(r+1\) vertex-disjoint chords. Here a free position may change its visible coordinates as well. This statement concerns existence; the counting result below fixes the trace at every position.

Use \(r+1\) disjoint copies of the distinguished-edge graph. Order the blocks so that all the distinguished \(u\)-blocks occur before a chosen private central connector and all the distinguished \(v\)-blocks occur after it. All vertex blocks are still at even hidden times. In each \(u\)-block insert a fresh private internal singleton marker \(s\). In the corresponding \(v\)-block reserve a private link from marker \(t\) to marker \(y\), using a further fresh coordinate \(x\). In place of its usual subdivision use the following list, where juxtaposition denotes the set of active coordinates:

$$
 t,\ st,\ stx,\ stxy,\ txy,\ xy,\ y.
$$

This list is induced by direct comparison. Only \(st\) is adjacent to the remote marker \(s\). Among old singleton or pair sites, \(stx\) could additionally meet \(sx\) or \(tx\), and \(txy\) could additionally meet \(ty\) or \(tx\). None is used: \(x\) is private and the edge \(ty\) is replaced. The pair \(st\) sees just \(s,t\); the pair \(xy\) sees just \(y\) among old markers. The weight-four site sees no old singleton or pair. Distinct detours have disjoint coordinate supports. This implements the distinguished edge by just one nonconsecutive adjacent visible pair, both of whose sites are internal to the respective variable blocks. The supplied colouring of every \(G-uv\) makes precisely these \(r+1\) disjoint pairs chords.

As in the preceding construction, insert one visible \(e\)-step in the private central connector at \(B\) to obtain an induced donor: all \(s\) are before this transition and all \(st\) after it. Ensure another unique nonadjacent site \(A\) precedes \(B\) within the same private portion, and append a fresh visible tail \(C\) to the last block. The ordinary \(e\)-interval lift from \(A\) to \(C\) restores precisely the \(r+1\) disjoint chords; every graph contact is in the same \(e\)-layer. If \(G\) is colourable, the previous construction lifts every copy without any free position. Conversely, each changed position belongs to at most one replica's vertex blocks, so at least one replica has all its vertex blocks intact. There its visible steps force a constant hidden state per block, and the full path's alternating cube parity forces every intact vertex block into the same hidden parity class, independently of changes at other positions. All edge markers of that replica still force distinct colours; its \(s,st\) pair does so as well, since hidden states of the same parity cannot be at distance one. This gives a proper \(q\)-colouring of \(G\). A new visible value at a free position cannot erase an existing obstruction between two unchanged chronological positions. This proof uses the direct (uncompressed) marker embedding.

## Exact counts at three hidden coordinates

Consider the same construction, now taking exactly \(2h\) hidden steps between two successive vertex blocks. Prescribe that the first hidden state has even parity. Write \(P_G(4)\) for the number of proper labelled four-colourings of \(G\).

On the four even vertices of \(Q_3\), the matrix counting two-step walks is \(I+2J\), with \(J\) the all-ones matrix: there are three walks from a vertex to itself and two to each other even vertex. Since \(J^2=4J\), the \(2h\)-step matrix is \(I+t_hJ\), where \(t_h=(9^h-1)/4\). The sufficiency proof above accepts every choice of walks joining successive vertex-block colours, and distinct walks give distinct ordered lifts. The exact parity-fixed count is therefore

$$
 F_G(t_h)=\sum_{\phi\ \text{proper }4\text{-colouring}}\ 
 \prod_{i=1}^{N-1}\left(t_h+\mathbf 1_{\phi(i)=\phi(i+1)}\right).
$$

Both starting parities give twice that count. The coefficients of \(F_G\) are nonnegative, and its leading coefficient is \(P_G(4)\) if this is nonzero. If no colouring exists, \(F_G\) vanishes identically. The sum of all coefficients is at most \(4^N2^{N-1}<8^N\). Choose \(h=2N\), so \(t_h>8^N\). Every term below degree \(N-1\) is then bounded in total by less than \(t_h^{N-1}\). Consequently

$$
 P_G(4)=\left\lfloor\frac{F_G(t_h)}{t_h^{N-1}}\right\rfloor .
$$

This reads the number of graph colourings from a single exact lift count; the trace uses \(O(N^2+|E(G)|)\) abstract markers. Its count and the integer divisor have polynomially many bits. The count is in \(\#\mathrm P\) since each ordered hidden sequence is a distinct polynomial witness. Thus exact counting with three hidden coordinates is \(\#\mathrm P\)-complete under polynomial-time counting reductions. For the colouring input one can use the standard hardness of the chromatic polynomial at four; adjoining one universal vertex instead reduces the three-colouring count to the four-colouring count with factor four. [Linial, *Hard enumeration problems in geometry and combinatorics*](https://doi.org/10.1137/0607036) · [Jaeger, Vertigan and Welsh, complexity of Tutte evaluations](https://doi.org/10.1017/S0305004100068936)

## Counting with any fixed number of hidden coordinates

**Theorem.** Counting ordered, labelled lifts is polynomial-time for zero, one or two available hidden coordinates and \(\#\mathrm P\)-complete under polynomial-time counting reductions for each fixed \(k\ge3\).

For two hidden axes, choose a reference hidden walk and prescribe the starting parity. If its pair equations are consistent, each component has two possible flips independently, giving \(2^c\) lifts for \(c\) components. Otherwise the answer is zero. Changing the parity doubles the positive count. At one hidden coordinate there are at most two starting states and thereafter everything is forced. At zero check the visible trace itself.

For \(k\ge3\), put \(q=2^{k-1}\) and let \(b\) be an even integer at least \(k\). On the \(q\) even vertices the matrix \(T\) for a uniformly random \(b\)-step hidden walk is doubly stochastic. Every entry is at least \(k^{-b}\), since every pair of even vertices has a \(b\)-step walk. With \(U=J/q\) and \(\alpha=qk^{-b}\), this writes \(T=\alpha U+(1-\alpha)S\) for a doubly stochastic \(S\). As \(SU=US=U\),

$$
 T^h=U+(1-\alpha)^h(S^h-U).
$$

In the construction use \(bh\) hidden steps per separator. The number of walks between any prescribed even labels is then between \((1-\varepsilon)\mu\) and \((1+\varepsilon)\mu\), where

$$
\mu=k^{bh}/q,\qquad \varepsilon=q(1-\alpha)^h.
$$

For fixed \(k\), choose \(h=O_k(N+\log N)\) so that \(\varepsilon\le1/(8Nq^N)\), by successive exact rational comparisons. The product of the \(N-1\) separator counts for any proper colouring, divided by \(\mu^{N-1}\), lies between \(1-N\varepsilon\) and \(1+2N\varepsilon\), using Bernoulli's inequality and \(\exp(N\varepsilon)\le1+2N\varepsilon\). At most \(q^N\) colourings occur. Hence rounding the parity-fixed count divided by \(\mu^{N-1}\) to the nearest integer recovers \(P_G(q)\), with absolute error before rounding at most \(1/4\). For the count over both starting parities, first divide by two. The reduction constructs one polynomial-size trace and uses exact integer arithmetic of polynomial bit length; \(\mu\) may be rational. This extends the three-axis hardness to every fixed \(k\ge3\). [Hardness of evaluation at fixed \(q\ge3\)](https://doi.org/10.1017/S0305004100068936)

### Counting under the single-terminal-chord promise

This hardness also holds with the explicitly supplied coil. To keep the count recoverable, order each gated clause as \(\operatorname{NAE}(a,b,c,z,\mathrm F)\) and use the triples

$$
 \operatorname{NAE}(a,b,w),\quad
 \operatorname{NAE}(\neg w,c,y),\quad
 \operatorname{NAE}(\neg y,z,\mathrm F).
$$

When the distinguished edge forces \(z=\mathrm F\), the final triple forces \(y=\mathrm F\). For a satisfied clause there are two choices of \(w\) exactly when \(a\ne b\) and \(c=\mathrm T\), and one choice otherwise. An unsatisfied clause gives no choice. Indeed, if \(a=b\) then \(w=\neg a\); when \(a\ne b\), the remaining condition on \(w\) is \(\neg w\lor c\).

Given a formula with \(n\) variables and \(m\) clauses, repeat each triple construction \(R=n+1\) times per clause with fresh auxiliaries. For each fixed admissible triple of input truth values, its colouring triangle has exactly two completions: the triangle vertex adjacent to the minority input must use the majority input colour, and the other two vertices may swap the remaining two colours. All triangles are independent once literal values and anchors are fixed. There are \(q!\) assignments of distinct colours to the three labelled anchors and the ordered vertices of the joined \((q-3)\)-clique. Consequently the full graph colouring count, divided by \(q!\,2^{3Rm}\), is

$$
 \sum_{j=0}^{m} N_j B^j,\qquad B=2^R ,
$$

where \(N_j\) counts satisfying assignments having exactly \(j\) clauses of the double-choice type. Since \(N_j\le2^n<B\), the base-\(B\) digit sum gives the number of satisfying assignments. Setting \(z=\mathrm T\) still produces the promised colouring of the graph with its distinguished edge omitted. The terminal half-edge of the marker embedding imposes exactly that graph edge, so the separator-walk counts above apply to the full graph. Composing the graph and lift count recoveries uses one oracle query with polynomial pre- and post-processing even under the coil promise. As a source hardness result, counting nonconstant triples is \(\#\mathrm P\)-complete, and each \(\operatorname{NAE}(a,b,c)\) is the conjunction of the ordinary clauses \(a\lor b\lor c\) and \(\neg a\lor\neg b\lor\neg c\), giving the ordinary counting-3-SAT hardness used here. [Creignou and Hermann, *On \(\#\mathrm P\)-completeness of some counting problems*](https://www.lix.polytechnique.fr/~hermann/publications/satcount.pdf)

## Existence when arbitrarily many coordinates are available

Let \(m\) be the number of visible pauses and \(r(s,t)\) the number between indices \(s<t\). There is some induced lift if and only if every nonconsecutive pair satisfies

$$
  \mathrm d(v_s,v_t)+r(s,t)\ge2 .
$$

The hidden distance can never exceed \(r(s,t)\). Conversely, assigning a new coordinate to each pause makes that distance exactly \(r(s,t)\). More economically, any fixed \(m\)-edge hidden snake suffices to lift **every** trace with \(m\) pauses satisfying this condition. Follow that snake only at the pauses. Its hidden distance is zero, one or at least two according as the number of intervening pauses is zero, one or at least two. This gives every required separation. The stationary trace with \(m\) pauses forces an \(m\)-edge hidden snake, so the least hidden dimension that works for every such trace is exactly \(\min\{k:a(k)\ge m\}\). For \(m=0\) zero hidden coordinates suffice.
