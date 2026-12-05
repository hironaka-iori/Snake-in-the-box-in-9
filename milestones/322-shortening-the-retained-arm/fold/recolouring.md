# Recolouring a projected snake

**The 131 archived 191-edge snakes are closed under taking every lift of every two-coordinate fold. The same is true of the 1,042 archived 190-edge snakes.** Each step may choose a different pair of axes. Consequently no sequence of these length-preserving steps can take an archived shape to an unarchived shape of the same length. The result also gives a recognition criterion. If a candidate of the same length has the same projected walk as one of the archived snakes, with the folded direction marked and allowing cube isometry and reversal, it belongs to that archive.

## All lifts of a given projection

Let the ordered original path have vertices $p_0,\ldots,p_L$. Fold two axes by replacing their bits with their XOR and retaining the other bits. Write $m$ for the mask of those two axes in the original cube. The possible original vertices over position $i$ are $p_i$ and $p_i\oplus m$. Associate one choice bit to each position.

For every consecutive pair whose edge uses an axis outside the pair, the two choices must agree. Opposite choices would change three bits. A step in the pair always changes one bit after lifting.

For every nonconsecutive pair $i,j$, the two choices must agree precisely when $p_j$ is at distance zero or one from $p_i\oplus m$. Equal choices preserve the original distance. Opposite choices on such a pair would therefore cause a repeated vertex or a chord. These conditions suffice since they cover all pairs. Join indices whose choices must agree. They can be reversed independently on each connected component. This is the component formulation of the general equations for a lift, expressed relative to a known valid lift.

Every component lies at one value of the folded bit. Complementing both original bits reverses all choices. Swapping the original axes reverses the choices at folded value one, leaving value zero fixed. Thus reversals of all choices at either folded value are cube isometries. Both folded values occur for these donors. With $c$ components there are $2^c$ ordered labelled lifts and $2^{c-2}$ representatives under these four isometries. Further equivalences can arise when comparing complete path shapes.

## Decisions in dimensions nine and eight

| Starting archive | Projections | $c=2$ | $c=3$ | $c=4$ | $c=5$ | Additional representatives | Shapes outside starting list |
|---|---:|---:|---:|---:|---:|---:|---:|
| 131 nine-cube snakes, 191 edges | 4,716 | 4,540 | 128 | 48 | 0 | 272 | 0 |
| 1,042 nine-cube snakes, 190 edges | 37,512 | 35,885 | 1,023 | 412 | 192 | 3,603 | 0 |
| 11 eight-cube snakes, 96 edges | 308 | 297 | 9 | 2 | 0 | 15 | 5 |

The additional-representative column excludes the original once for each choice of donor and folded axes. The enumeration independently checked every supplied path and every additional representative against all unordered vertex pairs. The canonical transition word compares shapes up to translation, permutation of coordinates and traversal reversal. The proof of completeness is the binary-choice argument above. [Enumeration](recolour.py) · [191-edge census](records-recolour.json) · [190-edge census](near190-recolour.json) · [Five eight-dimensional paths](eight96-recolour.json)

Among the 191-edge shapes, one recolouring joins 136 unordered pairs of distinct records. Their graph has 50 connected components: twenty of order one, eleven of order two, sixteen of order four, two of order eight and one of order nine. All 272 additional representatives correspond to different ordered pairs of distinct records.

Among 190-edge shapes there are 1,801 unordered pairs and 371 components. The largest has 125 shapes and 185 are isolated. Donor 4 has one additional representative equivalent to itself, accounting for the difference between 3,603 and twice 1,801. Donor 895 has just two components in each of its 36 projection equations, so all four labelled lifts for each pair differ only by the indicated coordinate isometries. [Connected components](recolour-graphs.json) · [Construction of the shape graphs](recolour_graphs.py)
