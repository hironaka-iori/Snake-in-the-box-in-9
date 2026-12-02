# Reconstructing all 131 records by moving an interval

Every archived 191-edge snake in $Q_9$ can be reconstructed from a shorter induced path by translating one contiguous interval and rejoining its two ends. Both connections can be longer than the Hamming distance between their endpoints, and both exterior arms can contain edges. One example takes an **181-edge donor to 191**. In the eight-cube the same operation takes a 74-edge donor to Carlson's 98-edge optimum using connections of lengths 5 and 19. [Verified witness for each record](ports/record-recovery.json) · [Constructions and independent five-cube comparison](ports/README.md)

## What limits this construction?

For a translation of weight at least two, each translated joining site must lie outside the closed neighbourhood of the entire donor. That means it belongs neither to the donor nor to the set of vertices adjacent to it. The proof uses symmetry of Hamming distance under translation; the accompanying criterion also detects all unwanted adjacencies between the three retained pieces before the connections are chosen. Among the 131 archived 191-edge paths, 127 have no such sites anywhere. The other four have two or three but admit no compatible interval. This eliminates direct reuse of all 131 as donors in this operation, regardless of the lengths of the two connectors. [Criterion, proof and donor counts](ports/README.md)

| Source of the shorter donors | Inequivalent donors | Greatest length with two shortest connections | Greatest length with exactly one longer connection | Greatest length with two longer connections |
|---|---:|---:|---:|---:|
| Reversing 191-edge constructions, at most 20 steps in the original two connections | 743 | 187 | 191 | 191 |
| Reversing 190-edge constructions, at most 14 steps in the original two connections | 3,958 | 188 | 190 | 190 |

These forward bounds cover every interval, every translation of weight 2 through 9 and arbitrary connecting paths for the listed donors. In particular the forward bounds do not inherit the length limits used to *generate* the two donor lists. A separate search used three-coordinate translations, shortest connections of three steps each and one freely editable position: no 192-edge construction from the 13,912 length-186 windows, no 193 from the 10,269 length-187 windows and no 194 from the 6,558 length-188 donors. Exactly one class of 92-edge donors yields Carlson's 98-edge path by that narrower operation. [Forward and inverse port enumerations](ports/README.md) · [Three-coordinate proof and eight-cube inverse](lifts/README.md) · [Coverage totals](lifts/coverage.json)

## Necessary conditions on a new record

**Any nine-dimensional snake using at most six of the eight patterns on a given coordinate triple has at most 187 edges.** If two missing patterns agree at any bit, the bound improves to 184. The 187-edge bound uses a classification of compatible nearly half-full six-dimensional fibres and a separate exclusion for five full fibres arranged along a hexagon. Its attainment in this class remains open. [Six-fibre classification and computation](fibres/README.md)

Every 192-edge snake in $Q_9$ must therefore visit all 4 bit patterns on each pair of coordinates, at least 7 of 8 on each triple, and at least 13 of 16 on each quadruple. The pair condition holds from 185 edges, the triple condition from 188 and the quadruple condition from 191. Choosing any three coordinates to redraw in an actual path of at least 188 edges gives a constraint graph that needs all four colours. The 131 archived 191-edge snakes, the eleven 96-edge eight-cube donors and Carlson's 98-edge snake all visit every pattern on every quadruple. [Parity proof and archive comparison](fibres/projections.md)

## What can be decided from a projection?

For each finite simple graph $G$ with at least two vertices, the written construction supplies a sequence of visible cube positions whose minimum additional dimension for an induced lift is $1+\lceil\log_2\chi(G)\rceil$. In particular, completing a prescribed trace is polynomial-time decidable for at most two hidden coordinates and NP-complete for every fixed number of at least three when the visible dimension may grow. The hard cases include a two-edge lift of a valid donor with one unwanted chord. The visible dimension for the fixed-trace reduction can be logarithmic in the size of its graph. [Proofs, counting results and sources](theory/graph-lifts.md) · [Smaller host cube and verified examples](compression/README.md)

For the particular nine-cube placements in Round 312 whose defects all meet at a single chronological position, freely redrawing three coordinates throughout the walk failed to produce 192 or 193. All 70,812 choices of a placement and three coordinates were decided. The same procedure constructed a 98-edge path from a 96-edge donor in the eight-cube. [Exact search and witness](colour/README.md)

The unrestricted project bounds remain $191\le a(9)\le230$. The upper bound is the contributor's theorem; a fresh independent rebuild of its full dependencies is outstanding. This round supplies written mathematical proofs, finite enumerations and explicit paths. [Next construction and pause point](PAUSED.md) · [Machine-readable checkpoint](checkpoint.json)
