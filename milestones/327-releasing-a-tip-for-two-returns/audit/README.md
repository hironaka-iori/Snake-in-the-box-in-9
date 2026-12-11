# Restoring the released tip

Write \(v'=v+256\) for the opposite copy of native site \(v\). Retain 88 edges of the initial 89-edge interval of donor 59. In the initial 88-edge window the exposed native tip is \(a=27\) and the omitted donor vertex is \(b=11\). For the neighbouring 88-edge window at offset one, \(a=8\) and \(b=0\). Require two other native runs, each entered and left by crossings. They may have any length. The following maps preserve these two returns and restore the 89-edge arm. Round 326 bounds the length after restoration by 190. A map losing at most one edge therefore excludes its input at every length from 192 upwards.

## Native sets

As in Round 326, enumerate all subsets of the native sites outside the arm which avoid its internal vertices. In each window there are eleven such sites. For both windows, all six native sets that retain \(b\) already satisfy the Round 326 hypotheses. There are six sets omitting \(b\) in which \(a\) is its only occupied native neighbour. Call these six sets clean. For the initial window, 27 further sets occupy 43, which is adjacent to 11. There are no other possibilities. For the offset-one window there are no such blocked sets. The classification includes singleton native endpoints and all extensions of the marked arm compatible with two returns.

## Which opposite mirrors must occur

For each clean set, every snake of length at least 191 contains **exactly one** of \(a'\) and \(b'\).

* If both are absent, \(a\) is a native endpoint. Append \(b\). This single-edge extension gives an upper bound of 189 on the input.
* If both are present, the induced snake contains the consecutive triple \(a,a',b'\), up to reversal. Replace \(a'\) by \(b\). The only native neighbour of \(b\) is \(a\) and its only possible opposite neighbour is \(b'\). The length is unchanged.
* Suppose only \(b'\) occurs. Then \(a\) is an endpoint. If \(b'\) is the other endpoint or lies immediately before it, trim that end through \(b'\) and append \(b\) at \(a\). Every removed vertex is opposite and neither return loses its crossing. In fact \(b'\) has no native neighbour in the input, and its neighbour beyond it, when present, is an opposite endpoint whose incident edge is horizontal. This maps length \(L\) to at least \(L-1\). Thus in a snake of at least 192 edges \(b'\) must lie at least two steps from either endpoint.
* Suppose only \(a'\) occurs. If \(a'\) is an endpoint, replace it by \(b\), preserving length. Hence above 190 the crossing at \(a\) must continue horizontally. Write \(y'\) for the following opposite vertex and \(d=a\mathbin{\oplus}b\mathbin{\oplus}y\), where \(\oplus\) is bitwise exclusive-or. The vertices \(a',b',d',y'\) are a square. If \(d'\) is unoccupied, replace \(a,a',y'\) by \(a,b,b',d',y'\) whenever \(b'\) has no retained opposite neighbours and \(d'\) has only \(y'\) as a retained opposite neighbour and has an unoccupied native mirror. This increases the length by two. If \(d'\) is occupied, it must immediately follow \(y'\), because it is adjacent to \(y'\) and differs from \(a'\). Replace the consecutive segment \(a,a',y',d'\) by \(a,b,b',d'\) when \(d'\) is the only retained opposite neighbour of \(b'\). This preserves length. Here retained vertices exclude the sites removed in the indicated replacement.

The neighbour conditions in the square substitutions ensure that all inserted vertices have exactly the two prescribed neighbours. For the first substitution \(b'\) and \(d'\) are consecutive new vertices, and \(b'\) also meets the new native vertex \(b\). Thus a clean construction of 192 edges must respect the mirror condition and prevent each applicable substitution.

## When 43 blocks the restoration of 11

In 15 of the 27 blocked masks, the returning component disjoint from 43 already agrees with a permitted Round 326 component. The other twelve masks use 62 in that disjoint return. Restoring 11 while preserving the entire second return is impossible for those twelve, since Round 326 requires 63 and excludes 62 from every native set. This fact limits the scope of this transfer method.

Six of the fifteen masks have a returned run \(43,47,t\), with \(t=45\) or \(63\). Let \(s\) be the other of \(45,63\). Replace \(43,43'\) by \(s,s'\) while retaining 47, \(t\), and the second return. If \(43'\) is an opposite endpoint, the new \(s'\) must have no retained opposite neighbour. Otherwise the next opposite vertex beyond \(43'\) must be adjacent to both \(43'\) and \(s'\). Their common neighbours are \(47'\), which cannot be occupied because 47 has native degree two, and the mirror of \(43\mathbin{\oplus}s\mathbin{\oplus}47\). Its native label is 59 for \(s=63\) and 41 for \(s=45\). If this vertex is the only retained opposite neighbour of the unoccupied \(s'\), the replacement preserves length. The modified 88-edge configuration is clean, so the preceding arm restorations apply.

A returned run ending \(t,47,43,42,42'\) allows another replacement when \(42'\) is terminal or one step from a terminal opposite vertex. Retain \(t,47\) and terminate with \(s,s'\), provided \(s'\) has no retained opposite neighbour and both new sites are free. The second return stays fixed. This operation loses one or two edges. Combine it with an arm restoration only when the total loss is at most one. The reproduced examples include this operation in both length-preserving and length-increasing combinations.

## Explicit samples

The table counts one constructed snake per native order, orientation and set of crossings, up to reversal. For each sample, the program checks vertex distinctness and adjacency throughout the nine-cube. Restored snakes also retain both specified nonterminal returns. The success counts describe only these finite examples.

| Retained donor edges | Native sets | Orders with examples | Examples restored with loss at most one |
| --- | --- | ---: | ---: |
| Initial 88 | Includes 11 | 312 | 312 |
| Initial 88 | Clean, omits 11 | 312 | 221 |
| Initial 88 | Occupies 43, omits 11 | 1,152 | 57 |
| Offset one, 88 edges | Includes 0 | 312 | 312 |
| Offset one, 88 edges | Clean, omits 0 | 312 | 273 |

[Enumeration and transfer procedure](restore.py) · [Exact native sets and sample counts](transfers.json) · [Before-and-after sequences](transfer-examples.json)
