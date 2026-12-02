# Switching between translated copies with one free vertex

Let $W=(w_0,\ldots,w_L)$ be any cube walk. At each position outside a set of free positions, choose either $w_i$ or $w_i\oplus h$, for the same translation vector $h$ throughout. At a free position any cube vertex is allowed. Seek an induced path $P$ of the same length. The starting walk may contain chords or repeated vertices. Translation of the entire output by $h$ identifies complementary choices.

**Theorem.** With at most one free position, all such paths belong to the following three constructions.

1. All fixed positions use the same copy. This leaves the usual single-vertex repair.
2. The translation changes two coordinates. Each fixed pair allows equal choices, different choices, both, or neither. These binary constraints and the attempted free vertex decide the reconstruction.
3. The translation changes four coordinates. Before the free internal position all vertices use one copy and afterwards all use the other. The two original steps through the free position use two distinct translated coordinates. The replacement steps use the other two translated coordinates in either order. Retain the resulting sequence exactly when it has no repetition or chord.

**Proof.** The parities of $w_i$ and $P_i$ both alternate with $i$. Their difference in parity is therefore constant over the entire sequence, including across free positions. If the weight $|h|$ is odd this fixes the choice of copy at every nonfree position. If $|h|$ is even and at least four, a mixed-copy pair across an ordinary step has distance at least $|h|-1\ge3$. Every contiguous run of fixed positions must therefore use just one copy.

More generally, let fixed positions $i,j$ in different copies enclose $t=j-i-1$ free positions. The original and final walks each take $t+1$ steps between those indices, so

$$
|h|\le \mathrm{d}(w_i,w_j)+\mathrm{d}(P_i,P_j)\le2(t+1).
$$

Indeed the two endpoint displacements differ by $h$. At equality both walks between these positions are geodesics. Their coordinate sets are disjoint and together give the support of $h$, since their symmetric difference has $2(t+1)$ coordinates. For one free position this gives case 3. A free terminal position separates no fixed runs. At weight two, simultaneously changing both copies preserves distances, so pair constraints depend only on equality or difference of the two binary choices. This proves exhaustion.

For example the walk $0000,1000,1100$ uses the first two axes. Translate its last fixed vertex by $1111$. The replacement $0000,0001,0011$ uses the other two axes; changing their order gives the other possible geodesic. For a longer walk the fixed prefix and suffix can forbid either choice through a nonconsecutive adjacency.

A four-dimensional repair with an actual chord starts with the one-edge donor $(0,2)$. Lifting its whole interval by bit $1$ gives $(0,1,3,2)$, whose endpoints are neighbours. Using translation $15$ after position one and choosing $4$ at that position gives the induced path $(0,4,12,13)$.

## Exact weight-four reconstructions

In $Q_8$, lifting all 96 steps of donor 901 by bit $8$, switching the suffix by translation $139$ and replacing the vertex at index one yields a verified 98-edge path. This was the only successful weight-four splice on the seventeen donor placements in which all defects share a single index. [99-vertex path](four-eight96-0-11-d-1.json) · [Four-cube constructions](four-four-control-0-1-d-1.json)

In $Q_9$, the 839 such placements from the archived 190-edge donors permitted only four choices of translation and cut after checking the fixed prefix and suffix. Neither of the two possible joining vertices worked in any of those four. The four placements from the 191-edge donors permitted no cut. Together with the weight-two and ordinary one-position computations, this excludes **every translation vector, with one free vertex at any position**, for these 843 lifted walks. [190-edge donors](four-near190-0-1042-d-1.json) · [191-edge donors](four-records-0-131-d-1.json) · [Splice enumeration](FourSplice.cs) · [Witness reconstruction](four_splice.py)

The same conclusion holds for every lifted walk with at most three defective index pairs in those two donor banks. Beyond the star cases, the disjoint two- and three-defect cohorts comprise 3,759 and 43,221 placements. Only sixteen further four-coordinate splices had compatible fixed portions, all among the final 142 donors of length 190 in the three-defect cohort. Neither possible corner worked in any of them. The two-coordinate solver and the four-coordinate solver selected exactly the same placements per donor and per cohort. The resulting 47,823 placements are excluded for every translation and every one-position repair. [Reconciled counts](../checkpoint.json) · [Per-donor reconciliation](../summary.py) · [All sixteen further splices](four-near190-900-1042-d3.json)
