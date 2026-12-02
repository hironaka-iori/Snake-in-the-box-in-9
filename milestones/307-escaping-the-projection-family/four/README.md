# Redrawing four coordinates and growing both ends

For an interval of a donor path in $Q_n$, project each vertex onto any $n-4$ coordinates, preserving its position in the sequence. All four omitted bits may change independently along the interval. After reconstructing an induced lift, extend both ends by any admissible steps of the full cube. A lift using a prescribed private corner parity at the first position represents both possible starting parities by translation. Every output path is compared with its stated donor projection, and all its vertex equalities and cube adjacencies are checked from its binary vertices.

## Why the constraints enumerate every lift

At position $i$ let $s_i=i+\operatorname{wt}(b_i)\pmod 2$, where $b_i$ is the visible vertex. The private corner has prescribed parity $s_i$. Its first three bits, $z_i$, determine its remaining bit as $s_i+\operatorname{wt}(z_i)\pmod 2$. Two corners on opposite parity sides are private neighbours exactly when the Hamming distance between their three-bit labels is zero or one. Two corners on the same side coincide exactly when their labels agree.

An ordinary visible step fixes the complete private corner, so successive positions joined by it share a label variable. For every pair at the same visible site, equal private parity requires different labels. Opposite parity requires label distance at most one for consecutive positions and at least two for any other pair. At neighbouring visible sites, prohibit equal labels at nonconsecutive positions of equal private parity. No other pair can cause a repeated vertex or a chord. The enumeration intersects these binary distance relations, propagates every domain restriction to adjoining variables, and branches on a variable with the fewest labels remaining.

When a visible site has at least three distinct antipodal pairs on each side of its private bipartition, choose the most frequently visited such site. Its private biadjacency matrix has centred rank two over $\mathbb F_2$. The rank-two rigidity theorem then places every labelled realisation in one orbit of the parity-preserving isometries of $Q_4$. Fix all the corners at this site to the positions they occupy in the donor and propagate. This fixes the frame globally. No further first-position or first-step normalisation is imposed in that case.

If there is no such site, translation normalises the first private label to zero. If the projection stays at any step, send the first private move to the fourth private axis, which also normalises the label after that move to zero. The group of six permutations of the first three private axes fixes these choices. At each branch try a single representative of each orbit under the subgroup that fixes every earlier chosen label. This includes every private lift up to a cube isometry. The original donor guides the order of the choices. Every pair of free tails occurs by first growing its left end and then its right end. A bound on constraint states applies to each distinct projected interval; a reached bound leaves that case unresolved. [Search and literal witness verification](four.py) · [Residual symmetry and branching](Regrow4.cs)

## Eight-dimensional comparison

For an alignment of two transition words form the bipartite graph of their axis labels, joining labels appearing at the same position. An occupied axis can be retained exactly when it and its partner form an isolated edge of this graph. Unused axes may also be paired. This recognises intervals with equivalent projections, including all relative permutations, translations and either direction. Comparing the 96-edge donors with Carlson's 98-edge path measures how long an interval can be retained when three, or alternatively four, coordinates are omitted. [Direct alignment calculation](strict_control.py)


Donor 30 gives a strict separation. Its longest common interval with Carlson's 98-edge path has 18 edges when three axes are omitted and 25 when four are omitted. The positive certificate gives both complete paths, the axis permutation, translation, omitted coordinates and positions of the matching interval. The four-coordinate search also reconstructed Carlson's path by redrawing a 90-edge interval of donor 15 and adding eight unrestricted steps. [Donor 30 and Carlson in a common frame](strict-q8-construction.json) · [All eleven donor comparisons](q8-intervals.json) · [Donor 15 reconstruction](q8-90-to98-0-1-step1-axes0-255-cap100000.json)

## Four strict nine-dimensional examples

Take the seven 189-edge donors in [the round 306 catalogue](../../306-joining-interior-segments/colour/outside-closure.json). Each of four further 189-edge snakes has the following exact property. Its longest common projected interval with any of the seven donors has 144 edges when three coordinates may be omitted, and 151 edges when four may be omitted. Hence an interval of any length from 145 through 151 distinguishes the two operations on each of these paths.

One construction for every example takes donor 4, counting from zero, and the 148-edge interval starting at vertex index 36. Omit coordinates 0, 3, 5 and 6. Each result has a one-edge left tail and a 40-edge right tail. The four shapes are distinct up to cube isometry and reversal. Each lies outside the preceding 3,752-shape family. They are also distinct from both 167-edge projection exits and the four literal 165-edge exits in this round. [Four complete 189-edge snakes and attaining intervals](strict-q9-constructions.json)

The maximum interval calculation is independent of the private-coordinate search. For an interval assign to each coordinate the set of step positions where the coordinate flips. An ordinary coordinate in the donor must have the same step-position set as its corresponding ordinary coordinate in the target. Conversely, any matching of equal sets yields identical projected walks after a translation. Distinct nonempty sets inside a single interval are disjoint. The maximum number of retained coordinates is therefore the number of common nonempty sets plus the smaller of the counts of unused coordinates. The calculation compares both directions and all offsets. Existence at a given interval length implies existence at every smaller length by trimming. [Direct alignment verification](separation.py)

## Four-coordinate search ranges

All rows use the same seven donors. A chart specifies a donor, an offset and a set of four omitted axes. Exterior growth covers all coordinate choices on both sides of each completed lift.

| Retained edges | Offset stride | Charts | Charts left unresolved | Distinct previously archived 191-edge outputs |
|---:|---:|---:|---:|---:|
| 189 | 1 | 882 | 0 | 0 |
| 181 | 4 | 2,646 | 0 | 0 |
| 168 | 1 | 19,404 | 0 | 0 |
| 158 | 1 | 28,224 | 0 | 32 |
| 148 | 4 | 9,702 | 3 | 56 |
| 140 | 12 | 4,410 | 11 | 59 |

At 168 all 19,404 charts give a maximum of 189, attained by the original donors. At 158 the maximum is 191, with all 32 record-length outputs in the previous archive. These two conclusions cover every offset and every set of four private axes. At 148 the sampled search found 21 different 189-edge paths outside the 3,752-shape family. At 140 the search visited 7,164,543,365 exterior states and found 24 different 189-edge paths outside that family. Eleven charts reached the constraint limit. The Python parent exited before storing its receipt, and its completed seven native rows were recovered by matching the complete donor input, reference archive and four compiled source files byte for byte, then repeating all literal checks. [Sampled 140-edge search](seven-140-to192-0-7-step12-axes0-511-cap4000.json) [Exact 168-edge census](seven-168-to192-0-7-step1-axes0-511-cap30000.json) · [Exact 158-edge census](seven-158-to192-0-7-step1-axes0-511-cap30000.json) · [Sampled 148-edge search](seven-148-to192-0-7-step4-axes0-511-cap10000.json)

The 140-edge sample adds three further 189-edge shapes beyond the 148-edge sample and the entire three-axis 148-edge census. Their longest three- and four-axis intervals are, respectively, $(144,144)$ for one shape and $(137,144)$ for the other two. Thus two further examples distinguish the operations on each interval length from 138 through 144. [Three complete additional snakes](additional-q9-constructions.json)
