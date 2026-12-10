# One missing interval in the opposite donor

Take two native induced paths in one facet of the nine-cube, a main component containing a specified 91-edge window and a returning component of at least two edges. The two native paths must be disjoint and have no edges between them. The native search extends both ends of each of the thirty windows from donors 30, 49, 59, 69 and 73 in every possible way. For each resulting main run it enumerates every induced returning path among the vertices outside its closed neighbourhood.

In the opposite facet choose a placed eight-dimensional donor and omit one nonempty internal string of consecutive vertices, retaining a nonempty initial and final fragment. Choose one fragment to connect the main component to the return. The other leaves the return and terminates the nine-dimensional snake. The bridge fragment must therefore contain at least one edge. One variant allows the terminal fragment to stop before its remaining source vertices are exhausted.

## Criterion and edge count

The native main tip, the near return tip and the far return tip prescribe three crossings. For fixed native paths and opposite fragments, the desired nine-dimensional path exists precisely when the corresponding opposite tips project to those three native sites and the occupied projections have no other intersection. Every edge of the hypercube between the two facets joins equal projected vertices. Within either facet the two pieces are already induced and mutually nonadjacent. This proves both directions.

If the native components have $s$ horizontal edges in total, the opposite donor has $L$ edges and the gap contains $h$ vertices, retaining both complete fragments gives $s+L+2-h$ edges. The opposite pieces have $L-h-1$ edges between them, and the three crossings add three. For example, 91 and two native edges with the 98-edge Carlson donor require a single missing vertex to reach 192.

For three ordered source vertices fix the first as origin and label each coordinate by its membership in the two differences to the other vertices. The three pairwise Hamming distances determine the four label multiplicities. A coordinate permutation carries the ordered source triple to a target triple, up to translation, exactly when it matches their four coordinate classes. An ordered pair of equal labels of size $m$ contributes $m!$ coordinate bijections. Once the permutation is chosen the first port fixes the translation.

## Two complete enumerations

The gap-based calculation enumerates every deep enough pair of fragments, both choices of bridge and both orientations of each nonsingleton fragment. For each compatible distance triple it lists all class-preserving permutations and rejects additional intersections. It also records the path obtained by stopping the terminal fragment immediately before its first unwanted intersection.

The endpoint calculation fixes the outer donor endpoint of the bridge and tries all $8!$ coordinate permutations. The images of the other two ports determine their indices $j,k$ in the opposite donor, oriented from its anchored endpoint. The bridge occupies positions 0 through $j$, and $k$ must lie at least two positions beyond $j$. If $k$ is internal, the gap is forced and a complete terminal fragment extends from $k$ to the other outer endpoint. If $k$ is that outer endpoint, the terminal fragment runs backwards and stopping it earlier enlarges the gap. Scanning this fragment until its first extra intersection therefore finds the best length for that placement over every gap size.

Each recorded construction includes its two source index intervals, coordinate permutation, translation and full ordered nine-dimensional vertex sequence. The independent Hamming-distance verifier checks every unordered pair. These results concern the listed native windows and the stated opposite-donor gap pattern.

## Exact and threshold results

The thirty input windows yield 92 inequivalent native occupancies. Twenty-four windows admit such an occupancy. The pairs of horizontal lengths of the main and returning paths, with their multiplicities, are $(91,2)$ in 40 cases, $(92,2)$ in 28, $(91,3)$ in 14, $(92,3)$ in nine and $(93,2)$ in one.

| Opposite donor catalogue | Maximum with two complete fragments | Maximum allowing terminal trimming |
| --- | ---: | ---: |
| [Carlson's 98-edge path](endpoint-carlson-192-1.json) | 115 | 123 |
| [Carlson and the 25 catalogued 97-edge shapes](endpoint-97plus-192-26.json) | 117 | 126 |
| [All 460 catalogued shapes of 96 to 98 edges](endpoint-96plus-192-460.json) | 125 | 129 |

The [independent gap enumeration](carlson-115.json) recovered both Carlson maxima. Over nominal lengths of at least 115 it examined 7,379,688 triple-compatible isometries and found three full-fragment placements, all at 115. The endpoint calculation covered 59,351,040 anchored isometries for Carlson and 1,543,127,040 for the larger 26-donor catalogue. The 115-edge extremiser has horizontal runs 92, 16, 2, 2 and three crossings. The 123-edge extremiser has horizontal runs 92, 6, 2, 20 and three crossings.

The wider catalogue adds 434 different 96-edge shapes. Its endpoint calculation exhausts 27,301,478,400 anchored isometries, counting the permutations with the same pair of inverse images together. Of these, 2,215,456,584 place the other ports in the required order and 236,006,223 give a bridge with no extra native contact. The 125-edge and 129-edge optima use different 96-edge opposite donors. Their [independent witness replay](witness-replay.json) decodes the original archived transition words, reconstructs the placed fragments and crossing sites, and checks respectively 7,875 and 8,385 vertex pairs.

The [gap-based 460-donor threshold enumeration](96plus-192.json) independently exhausted 24,975,264 compatible relative isometries at nominal length 192, 1,142,280 at 193 and 34,032 at 194, the greatest possible nominal length here. None produced a 192-edge snake, including when the terminal fragment could end early. The complementary search over the entire catalogue down to nominal length 117 was interrupted by the memory reserve. At lower lengths the broad upper bounds therefore rest on the completed endpoint enumeration. The catalogue consists of the stored paths, reduced up to cube isometry and reversal.

Run each search through the repository resource guard. The three stages of `campaign.py` are `carlson`, `attainment` and `catalogue`. Use `endpoint_replay.py 97plus-192.json --limit 26` and `endpoint_replay.py 96plus-192.json --limit 460` for the two larger exact catalogue maxima. The labelled extremisers can be replayed with `audit_witnesses.py`.
