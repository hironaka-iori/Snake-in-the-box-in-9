# Lifting a prescribed walk after combining two coordinates

Let $d\ge 2$. Write a vertex of $Q_d$ as $(z,u,v)$, with $z\in Q_{d-2}$ and $u,v\in\{0,1\}$. The map

$$
\pi(z,u,v)=(z,u\oplus v)
$$

identifies the two vertices that differ in both chosen coordinates. Each cube edge projects to an edge of $Q_{d-1}$. Every pair of neighbouring fibres contains an edge, so the underlying simple quotient graph is $Q_{d-1}$. A projected walk may revisit a vertex. Its number of edges equals the number of edges in any lift.

## A criterion for a walk of any length

Let $q_0,\ldots,q_L$ be an ordered walk in $Q_{d-1}$. Prescribe any subset of the lifted vertices as anchors at their specified indices. An anchor must lie in the given fibre. At each index $t$, choose a representative $r_t$ of the fibre, put $m=(0,\ldots,0,1,1)$, and write the lifted vertex as $r_t\oplus b_t m$, where $b_t\in\{0,1\}$.

For each $s<t$, determine which values $h\in\{0,1\}$ make the Hamming distance from $r_s$ to $r_t\oplus h m$ equal to one if $t=s+1$, or at least two if $t>s+1$. An empty set of values rules out a lift. If precisely one value $h$ is allowed, join $s$ and $t$ by an edge labelled $h$. Both values impose no equation. Each anchor determines its own bit.

**Theorem.** An anchored induced lift exists exactly when every pair has an allowed value, every cycle has label sum zero modulo two, and the prescribed bits in each connected component agree after transport along its edges. When these conditions hold, the number of ordered labelled lifts is $2^c$, where $c$ is the number of connected components containing no anchor. Isolated positions count as components.

**Proof.** The actual pair distance depends on the bits through $b_s\oplus b_t$. The pair conditions enforce every consecutive adjacency and ensure distinctness and nonadjacency for every nonconsecutive pair. An edge labelled $h$ imposes $b_s\oplus b_t=h$. Summation along a cycle gives zero on the left. Conversely, choose a root in each component and determine every bit by adding the edge labels on a path from the root. Cycle consistency makes this independent of the path. The anchors prescribe a unique root bit in every component they meet if and only if their prescriptions agree. Either root bit works in every remaining component. Each assignment gives a different ordered lift.

## Computing the constraints directly

Write $q_t=(z_t,a_t)$. Choose $r_t=(z_t,0,a_t)$, so the lifted square word is $(b_t,b_t\oplus a_t)$. Put $k=d_{\mathrm H}(z_s,z_t)$. If $a_s\ne a_t$, the lifted distance is $k+1$, independently of the bits. If $a_s=a_t$, it is $k+2(b_s\oplus b_t)$.

| Positions | Condition on the projected vertices | Consequence |
|---|---|---|
| Consecutive | $a_s=a_t$, hence $k=1$ | $b_s=b_t$ |
| Consecutive | $a_s\ne a_t$, hence $k=0$ | Both choices work |
| Nonconsecutive | $a_s\ne a_t$ and $k=0$ | A chord is unavoidable |
| Nonconsecutive | $a_s=a_t$ and $k\le1$ | $b_s\ne b_t$ |
| All remaining nonconsecutive pairs | | Both choices work |

Thus one can contract every maximal run with constant $a_t$, since its bits must agree. Subject to the unavoidable-chord check, every remaining constraint requires two runs to receive opposite bits. A constraint within a single run precludes a lift. Otherwise the resulting graph must be bipartite, and its two-colourings must agree with the anchors. A proper colouring gives the actual lifted vertices directly from the displayed square words.

## Relifting a known snake

When $r_t$ is the actual vertex of a known induced lift, relative difference zero always works for every pair. A pair forces equal toggle bits precisely when $a_s=a_t$ and $d_{\mathrm H}(z_s,z_t)\le 1$. For equal $z$ in that case, distinct occurrences use opposite square words and one toggle would identify them. At base distance one, toggling one square word exchanges equality and inequality of the two square words. This reverses adjacency. At larger base distance or at opposite square parities, either toggle difference preserves the required relation.

For each $a\in\{0,1\}$, take the graph induced in $Q_{d-2}$ by the occupied $z_t$ with $a_t=a$. Occurrences of the same $(z,a)$ belong to one toggle component, and neighbouring occupied base words connect their components. The independent operations therefore toggle both chosen coordinates at every occurrence of any chosen component. Fixing the values of the original snake outside a proposed change allows precisely the components entirely disjoint from those anchored positions to be toggled. With a changed projected walk, the signed constraints above determine the permitted rerouting from that walk and its anchors, even when no initial lift is known.

The component classification and count for a known lift are the fixed-parity case of the [Round 205 two-coordinate history theorem](../205-slice-certification/MATHEMATICAL_NOTE.md). Allowing the common parity offset in that theorem doubles the count because it includes the walk with all $a_t$ complemented. Its component operations were studied separately in [Round 202](../202-parent-compatibility/MATHEMATICAL_NOTE.md). The [Round 286 one-coordinate projection](../286-all-crossings-of-a-projected-interval/METHOD.md) deletes a coordinate and contracts its crossing edges. There a simple projected path can acquire additional edges on lifting. The two-coordinate map here retains every step. Seeking a longer snake by this method requires a longer projected walk.

This is a written proof. The criterion decides only the walk and anchors supplied to it.
