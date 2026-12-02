# How close are the 96-edge snakes to Carlson's 98-edge snake?

For three of the eleven archived 96-edge donors in the eight-cube, either parity can be retained in its entirety in a suitable placement of Carlson's 98-edge path. For a fourth donor, one parity can be kept intact and the other loses just one site. For the remaining seven donors, **at least eleven sites of either chosen parity must be omitted**, even when the placement is chosen to maximise the overlap.

| 96-edge donor | Minimum omissions among the 49 even-indexed sites | Minimum omissions among the 48 odd-indexed sites |
|---|---:|---:|
| 15 | 0 | 0 |
| 16 | 0 | 0 |
| 17 | 0 | 0 |
| 30 | 14 | 13 |
| 49 | 13 | 14 |
| 59 | 13 | 13 |
| 69 | 14 | 14 |
| 73 | 14 | 14 |
| 99 | 11 | 13 |
| 114 | 12 | 13 |
| 901 | 1 | 0 |

For each donor parity separately, the calculation maximises the number of its sites present in a translated and coordinate-permuted copy of Carlson's path. Either target parity is possible. The two column minima may use different placements. Reversal changes neither parity subset of a 96-edge donor. The comparison is with this particular 98-edge construction.

There are $8!\,2^8=10,321,920$ cube isometries. After fixing the parity, dropping the last coordinate gives a bijection to the 128 possible seven-bit strings. Intersections can therefore be counted exactly with two 64-bit masks. For each of the two target parities the ledger also gives the number of maximisers, an attaining map, the omitted donor sites and the 99 vertices of the transformed 98-edge path. Each chosen map was applied again in full eight-dimensional coordinates and the resulting path and overlap were checked. [Full comparisons and constructions](eight-overlaps.json) · [Enumeration](Overlap.cs) · [Reconstruction in original coordinates](overlap.py)

The nine-dimensional result requires four omissions from each parity to surpass an archived 191-edge donor. The eight-dimensional comparison explains why exploring substantially larger changes remains constructive. In this known improvement from 96 to 98, a search allowing only four omissions would miss Carlson's path starting from seven of the eleven donors. [Nine-dimensional reconstruction](../parity/README.md)

## Keeping sites on both parities in the same placement

Maximising the entire intersection with a single isometry gives the following exact quantities. The 98-edge path has 99 vertices and the 96-edge donor has 97. The number of new vertices is therefore two more than the number omitted.

| 96-edge donor | Most sites retained | Fewest sites omitted | Fewest new sites |
|---|---:|---:|---:|
| 15, 16, 17 | 97 | 0 | 2 |
| 30, 69, 73 | 67 | 30 | 32 |
| 49 | 69 | 28 | 30 |
| 59 | 68 | 29 | 31 |
| 99 | 72 | 25 | 27 |
| 114 | 71 | 26 | 28 |
| 901 | 96 | 1 | 3 |

For the seven distant donors any reconstruction of this 98-edge shape therefore needs at least 27 new sites, and in three examples the exact minimum is 32. All simultaneously attainable pairs of parity overlaps which cannot be improved in either coordinate without losing sites in the other are saved with an explicit placement and multiplicity. [Exact counts and attaining paths](eight-joint.json) · [Joint enumeration](joint.py)
