# Which prescribed visits fit in a four-cube?

For a specified bipartition let \(M\) be its zero-one adjacency table. Centre the table over the two-element field by adding the reference row and column and their common corner to every corresponding entry. Let \(r\) be the binary rank of the result. Let \(R\) and \(C\) be the greatest multiplicities of identical rows and columns in the original table. The table admits a parity-preserving induced embedding in \(Q_4\) precisely when

$$
r+\lceil\log_2 R\rceil+\lceil\log_2 C\rceil\le2.
$$

This formula applies when both sides are non-empty. With one side empty, the opposite side may contain at most eight vertices. At rank two the 192 labelled placements form a single orbit under parity-preserving cube isometries. In a projected snake, the table for one fibre specifies precisely the edges joining consecutive visits within that fibre. Interactions with neighbouring fibres must be imposed separately. The proofs, including reconstruction of coordinates and the eight-vertex capacity, appear in Theorem 37.51, Corollary 37.52 and Proposition 37.53 of the [research paper](../../../paper/pdf/snake9_research.pdf#page=217).

## Independent finite comparisons

The first comparison enumerates the 65,536 labelled four-by-four zero-one matrices. It compares the rank criterion with direct placement of four distinct vertices of each parity of \(Q_4\), allowing arbitrary order on each side. The methods agree on all matrices, of which 13,386 admit a placement.

The second comparison enumerates all 65,536 subsets of the four-cube using adjacency in the original four coordinates. Exactly 14,911 induce a disjoint union of paths, counting the empty set. For each such forest, the component orders and the endpoint parity of each odd-order component determine its type up to a parity-preserving graph isomorphism. Independently constructing all potential types with at most eight vertices on either side gives 3,735 inputs to the rank criterion. Its 118 accepted types coincide exactly with the set of types found on the cube.

| Number of components | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Realised types | 1 | 12 | 33 | 35 | 23 | 8 | 2 | 2 | 2 |
| Greatest number of vertices | 0 | 8 | 8 | 8 | 8 | 7 | 6 | 7 | 8 |

An induced linear forest cannot occupy nine vertices of a four-cube. In particular a 193-vertex snake in \(Q_9\) occupies at least 25 projected vertices for every projection onto five coordinates. [All signatures and counts](spectrum.json) · [Enumeration](spectrum.py) · [Execution receipt](runs/)
