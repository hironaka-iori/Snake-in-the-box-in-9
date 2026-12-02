# Parity overlap between the two families of record snakes

The comparison pairs each of the 80 parity-support classes from the 127-shape family with each of the six classes from the four-shape family. Every support has 96 vertices of one parity. For a coordinate permutation \(p\) and translation \(h\), the quantity maximised is \(\lvert A\cap(p(B)\mathbin{\mathrm{xor}}h)\rvert\). The permutation sends original coordinate \(i\) to coordinate \(p(i)\). A parity-incompatible translation gives zero intersection.

Once a support's parity has been specified, its low eight bits determine its ninth bit. After permuting all nine coordinates, the calculation therefore packs the resulting support into four 64-bit words. Each of the 256 translations of the low eight bits gives precisely one parity-compatible nine-bit translation. Six of those translation bits permute bit positions within a word. The other two permute the four words. Intersection size is computed by counting the set bits in the four pairwise word intersections.

For efficiency, nearby supports may first be translated independently and grouped into their union. All members of a group are placed on a common parity. Each group-pair intersection bounds the overlap of every pair of its members in that frame. A comparison is skipped only when this upper bound cannot exceed the attained value. Independently translating a group member leaves its unrestricted orbit unchanged. The coordinate permutation and the two recorded preliminary translations determine the final translation between the original supports. The Python driver checks the attaining map directly on their original 96-element sets. [Source classes](../classes.json) · [Complete permutation and translation enumeration](overlap.cpp) · [Recovery of the attaining map](overlap.py)

## Exact single-parity result

**The greatest cross-family overlap is 67 sites out of 96.** Every pair of supports from different families therefore differs by at least 29 omissions on either side, in every relative frame. All 480 pairs and 44,590,694,400 nominal parity-compatible placements were covered. Two different partitions into union bounds gave the same maximum. An identity comparison recovered 96 sites. [All class-pair maxima](overlap-0-80-v-80-86-p0-362880-u122-at61.json) · [Second complete enumeration](overlap-0-80-v-80-86-p0-362880-u111-at67.json) · [Identity control](overlap-3-4-v-3-4-p0-300-u96.json)

| Pair maximum | Number of class pairs |
|---:|---:|
| 62 | 28 |
| 63 | 134 |
| 64 | 165 |
| 65 | 105 |
| 66 | 46 |
| 67 | 2 |

The maximising pairs of classes are \((3,80)\) and \((3,82)\). Each has exactly one attaining map in the coordinates of the class catalogue. For the first pair, send the nine coordinates of class 80, in order, to \(6,3,0,4,8,1,5,2,7\), then translate by 492. The 67 points of intersection are listed in the ledger. Translating these two placements back into the paths from which the classes came gives eight pairs of actual donor snakes. Their total overlaps range from 122 to 124. Donor 20 with either 127 or 128 attains 124, split as 67 and 57 between the two parities. [Eight explicit placements of original donor paths](parity-attaining-donor-frames.json) · [Coordinate recovery](parity_attainers.py)

## Whole paths in a common frame

For the full-path comparison, replace the ninth coordinate in the storage address by the parity of the vertex. This is an invertible linear change of binary coordinates. A path then occupies eight 64-bit words, four per parity. All 512 translations are enumerated in this representation, and the two intersections can be counted separately in the same signed permutation. The two objective values are the sum of the two parity counts and their smaller value. Each search branch is pruned only when neither objective can improve (and the requested reporting threshold is also out of reach). [Full-path enumerator](joint.cpp) · [Literal witness recovery](joint.py)

**The largest full-path overlap is 130 of 192 vertices.** Every path in one component therefore has at least 62 vertices absent from every isometric copy of a path in the other component, and their symmetric difference has size at least 124. Donor 4 and donor 129 attain 130. Send the axes of 129 to \(7,2,0,4,6,1,5,3,8\) and translate by 426; the counts on the even and odd vertices of donor 4 are 64 and 66. Across every pair and every frame the smaller parity count is at most 64; this bound is attained. The computation covers all 508 pairs under all 185,794,560 cube isometries. Two choices of union bounds returned the same results. [Full-path placements and all pairwise maxima](joint-0-127-v-127-131-p0-362880-u237-at124.json) · [Second complete grouping](joint-0-127-v-127-131-p0-362880-u221-at130.json)

| Maximum full-path overlap | Number of donor pairs |
|---:|---:|
| 125 | 48 |
| 126 | 193 |
| 127 | 172 |
| 128 | 74 |
| 129 | 15 |
| 130 | 6 |

Each of the six maximising donor pairs has exactly one frame attaining 130. Donor 4 attains it against donors 129 and 130. Donor 24 attains it against all four members of the other component. In every such frame, consider all candidate induced paths with vertex sets \(X\) satisfying \(A\cap B\subseteq X\subseteq A\cup B\). An unrestricted branch search on these six placements, together with an additional 129-overlap placement of donors 2 and 127, examined 74,827 states and exhausted every case. The largest length in each of these seven families is exactly 191 edges: the two original paths provide attainment, and no candidate reached 192. [Exact hybrid decisions](hybrid-joint-130-240000-20.json) · [Verified branch-search driver](hybrid.py)
