# Replacing a block between its original tips

An ordered $d+2$-edge induced path between specified vertices of $Q_n$ at Hamming distance $d\ge2$ has exactly one repeated coordinate label. Either one of the $n-d$ outside axes occurs twice, or one of the $d$ differing axes occurs three times. In each case the successive copies of the repeated label must be at least three places apart. This condition suffices because every subword containing repeated labels then also contains at least two distinct singleton labels. All other subwords have Hamming distance equal to their length.

There are exactly

$$
d!\left((n-d)\binom{d}{2}+\binom{d-2}{3}\right)
$$

such paths. For two copies, there are $\binom d2$ pairs of positions with the required spacing. For three copies, subtracting $0,2,4$ from the successive positions gives a three-subset of $d-2$ positions. The other labels can be freely permuted. For a bridge inside two retained arms, the exterior may exclude some or all of these choices. [Construction and independent formula comparison](fixed.py)

The fixed-exterior search takes a consecutive interval of a donor with $h$ edges and deletes its internal vertices. Its two tips and the vertices of its terminal runs retain their original coordinates. It seeks every placement admitting a bridge of $h+2$ edges. Every non-tip vertex of the exterior and every neighbour of such a retained vertex is forbidden to an internal bridge vertex. The exterior is already induced. A breadth-first search from the second tip gives a distance lower bound in this residual graph. Any vertex adjacent to the first tip can occur only at the first step. A chord-free depth-first search checks each permissible continuation. Its cap applies separately to each deletion and the output lists every unfinished deletion. A positive gives the full longer vertex sequence and is verified independently. [Residual graph and construction](Fixed.cs)

## Complete ranges and controls

For all 1,042 archived nine-dimensional 190-edge donors, removing any interval of 1 through 32 edges and retaining its tips in place cannot give a net two-edge improvement. The search exhausted 5,818,528 cuts and 891,591,833 partial paths. Each interval includes its two end vertices, and the cut may meet either endpoint of the donor. [Lengths 1–16](q9-all-1-16-100000.json) · [Lengths 17–32](q9-all-17-32-100000.json)

The eleven eight-dimensional 96-edge donors likewise give no 98-edge path over all 22,308 cuts of lengths 1 through 24. Their terminal runs can behave differently when allowed to move. [Fixed cuts](q8-all-1-24-100000.json) · [98-edge construction after moving a terminal run](../translated/README.md)

The two positive controls shorten a four-edge interval to a two-edge geodesic. In Carlson's 98-edge snake, the interval begins at vertex position 35. In nine-dimensional 191-edge donor 0, it begins at position 124. The search recovers the original length in each case. A separate direct enumeration checks the two terms of the displayed formula independently for $d=2,3,4,5$ in dimensions eight and nine. [Eight-dimensional control](control8-all-2-2-1000000.json) · [Nine-dimensional control](control9-all-2-2-1000000.json) · [Formula counts](formula-controls.json)
