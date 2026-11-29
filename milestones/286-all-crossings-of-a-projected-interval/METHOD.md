# Lifting criterion for an ordered projection

Fix a coordinate and identify the cube with two copies of a lower-dimensional cube. Project an induced path and merge consecutive equal vertices. No projected site can reappear later. Its two copies in the original cube are adjacent, so using both forces them to be consecutive. Thus the contracted projection is a simple ordered path, although it may have chords.

Let $q_0,\ldots,q_m$ be any simple path in the lower-dimensional cube. A chord is an edge $q_iq_j$ with $j>i+1$. Choose a set $D$ of positions to visit in both faces. Starting in either face, follow the projected order and cross at each position in $D$. The length is $m+|D|$.

**Theorem.** This construction is induced exactly when:

1. Consecutive positions do not both belong to $D$.
2. No endpoint of a chord belongs to $D$.
3. Each chord has an odd number of positions of $D$ strictly between its endpoints.

**Proof.** Consecutive doubled sites would use all four vertices of a square and produce an extra edge. A doubled chord endpoint sees the other endpoint in whichever face it occupies. Two single chord endpoints must occupy opposite faces, which is exactly the odd-crossing condition. Conversely, a site used twice supplies exactly its prescribed vertical edge. Consecutive projected sites share precisely their prescribed horizontal edge because at most one is doubled. Nonconsecutive projected sites that are neighbours lie in opposite faces by the chord conditions. All other projected pairs are too far apart to create an edge. These checks exhaust the pairs.

## Exact maximisation

Mark the chord endpoints. In a gap of $t$ unmarked positions, the maximum possible number of doubled positions is $c=\lceil t/2\rceil$. Every count from zero to $c$ is realised by taking alternate positions starting at the first. Marked sites separate the gaps. At the first and last gaps there is no prescribed outer face. In an internal gap the count must have parity equal to the difference of the two bounding face bits. Its largest feasible value is $c$ or $c-1$ according to that parity. A zero-length gap requires equal faces. If there are no marks, the answer is $m+\lceil(m+1)/2\rceil$.

The first calculation joins marked sites with the required opposite or equal face assignments, then maximises over the remaining face choices. Globally interchanging the two faces is immaterial. The second calculation assigns one binary variable to each nonempty internal gap. Its value is the loss of zero or one from the maximum count there. Every chord prescribes an equation modulo two for these losses. Gaussian elimination and enumeration of the remaining variables give the least total loss. Both methods bound each contiguous interval separately, since trimming the projection can remove a chord and free new crossing sites.

For the archive enumeration the original donor is an explicit lower bound on its own maximum for each axis. Bounds from the number of unmarked sites and the sum of the independent gap capacities discard intervals that cannot improve the current value. The independent calculation verifies the final per-axis values from the saved witnesses or donors. The second calculation counts the short intervals discarded by the unconditional alternating-site bound as part of the full denominator. Inputs are the two fixed project archives, the eleven 96-edge parents in Round 248 and the published 98-edge example identified in Round 276.

The criterion applies to any prescribed simple projected path. The numerical ceiling of 191 depends on the enumerated projections. It does not exclude paths with a different order.
