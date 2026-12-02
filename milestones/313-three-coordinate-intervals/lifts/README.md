# How can a translated interval gain six edges?

For an induced path $P=(p_0,\ldots,p_L)$, choose three distinct coordinate bits with sum $m$. Select any interval $[i,j]$, including either endpoint. Traverse $P$ through $p_i$, cross to $p_i\mathbin{\oplus}m$ in three steps, follow the translated interval, cross back to $p_j$ in three steps, and follow the rest of $P$. The six orders of the coordinate bits at each port are independent. The interval may already cross any of the three coordinates. One chronological vertex may then change, including an endpoint. The final path must be induced.

## Forward criterion

The retained exterior and the translated interval inherit their internal distances. For $i<j$, a defect between these pieces is a pair $(k,h)$ with $i\le k\le j$, with $h\le i$ or $h\ge j$, and with $\mathrm d(p_k\mathbin{\oplus}m,p_h)\le1$. Because the crossing route has three edges, every such pair is a genuine nonconsecutive conflict. For an interval of one edge the two retained old ports also give a chord. For a zero-edge interval both old ports coincide. The first and last connector neighbours either coincide as a second disjoint repeat, or give two disjoint chords to opposite copies of the old port. Therefore one changed vertex cannot repair a zero-edge interval.

One change can remove a nonempty set of defects only when they all share an index. To detect a common translated index among $d$ cross-piece defects, use $d\sum k^2=(\sum k)^2$, and use the analogous equality in $h$ for a common retained index. Defects involving a retained index $h\le i$ survive every extension of the right boundary. If these persistent defects have no common index, all longer intervals with that left boundary can be rejected. Otherwise explicitly include each of the four intermediate connector vertices in the defect calculation for all 36 choices of port order. At each surviving common centre, examine every vertex meeting its fixed chronological neighbours and check all remaining distances. [Exact calculation](SixMore.cs) · [Source reconstruction and distance verification](six.py)

## Inverting the construction on an optimal eight-cube snake

**Exactly one class of 92-edge donors produces Carlson's 98-edge snake by this operation, up to cube isometry and reversal.** In Carlson's fixed orientation there is one successful placement. Its interval contains the whole donor, its translation has mask 7, and its two port routes use bits $(1,2,4)$ and $(4,2,1)$ when read from the old ports. Chronological position 98 is changed.

To prove completeness, fix Carlson's path $Q$. Immediately before the optional correction the walk is either $Q$ or differs at exactly one vertex. Each of the 97 internal positions has one possible alternative square corner. Each endpoint has seven alternative neighbours of the next vertex. This gives $1+97+14=112$ intermediate walks. In each, the two proposed port segments have three distinct edge coordinates each, and their coordinate sets must agree. Their positions and the common mask uniquely determine the candidate donor after removing their intermediate vertices and translating the connecting interval back. Among 35,680 such pairs, exactly one gave an induced donor. Applying a cube isometry or reversing an arbitrary proposed reconstruction puts its target in the chosen frame, proving the assertion for every potential donor. [Inverse enumeration and donor vertices](inverse-eight.json) · [Reconstruction](inverse.py)

Independently, the forward search on all 39 inequivalent 92-edge windows of the eleven archived 96-edge donors recovered the same 98-edge path. The donor is the window starting at index 3 of the archived 96-edge donor numbered 15. In the four-cube every one of 432 choices for a one-edge donor was independently compared with all 384 labelled, oriented seven-edge snakes. Both calculations excluded all 432. [Eight-cube construction and both vertex lists](eight92-0-39.json) · [Four-cube complete comparison](q4-0-1.json)

## The marked nine-cube donors

For the sixteen 187-edge donors containing the prescribed five-face and the 28 distinct 186-edge one-end truncations, no nonzero interval and mask even gave an empty or single-centre defect graph on the retained arms and translated segment. Consequently the obstruction already holds before prescribing port length or order: inserting arbitrary connecting paths between these fixed pieces cannot remove their disjoint conflicts with only one edited vertex. [187-edge donors](marked187-0-16.json) · [186-edge donors](marked186-0-28.json)

## All 186- and 187-edge windows of the 188-edge catalogue

Each of the 6,558 catalogued 188-edge paths supplies three 186-edge windows and two 187-edge windows. After identifying coordinate permutations, translations and reversal, there are 13,912 and 10,269 distinct donors, respectively. Source indices and window offsets fix their representatives. In the table, a defect star is a nonempty set of nonconsecutive conflicts all incident to one chronological position.

| Source edges | Target edges | Donors | Choices of mask, interval and port orders | Defect stars | Corrected paths |
|---:|---:|---:|---:|---:|---:|
| 186 | 192 | 13,912 | 739,504,491,264 | 494 | 0 |
| 187 | 193 | 10,269 | 551,695,699,296 | 0 | 0 |
| 188 | 194 | 6,558 | 356,072,643,360 | 0 | 0 |

No uncorrected path was induced at these targets. For 1,156 of the 186-edge donors, 4,252 of the 187-edge donors and 4,167 of the 188-edge donors, every nonzero-length choice already had conflicting pairs without a common centre before placing the ports. [All three reconciled rows and marked-source counts](coverage.json) · [186-edge window provenance](windows-186.json.gz) · [187-edge window provenance](windows-187.json.gz) · [Reconciliation](reconcile.py)

An inverse calculation for the 191-edge nine-cube catalogue remains prepared for a subsequent round. The completed inverse conclusion above concerns Carlson's eight-dimensional path.
