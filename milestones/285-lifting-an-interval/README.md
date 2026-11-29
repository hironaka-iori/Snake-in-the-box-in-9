# Round 285. Lifting one interval and trimming both ends

Choose one of the nine coordinates and a consecutive donor interval of at least two edges lying in one face perpendicular to it. Replace that interval by its translated copy in the other face, inserting one crossing at each end. Permit arbitrary trimming of either donor end outside the interval. A surviving donor segment of length \(m\) gives a candidate of length \(m+2\).

| Donor bank | Donors | Choices of coordinate and interval | Greatest resulting length | Attaining choices |
|---|---:|---:|---:|---:|
| 190 edges | 1,042 | 18,682,116 | 191 | 8 |
| 191 edges | 131 | 2,311,972 | 188 | 1 |

The eight 191-edge outputs match eight distinct archived 191-edge snakes up to translation, permutation of the axes and reversal. The only attaining move for the second bank uses donor 191-67. [All nine attaining sequences and their origins](attainers.json)

## Exact trimming rule

Write \(e\) for the bit being changed and \(i,j\) for the ends of the chosen interval. In the opposite face, mark every donor site at distance zero or one from some translated site \(p_k\mathbin{\oplus} e\), with \(i\le k\le j\). Keeping any marked site would repeat a vertex or make a chord. On the left, trim through the last marked index preceding \(i\). On the right, trim from the first marked index following \(j\). If either side has no mark, retain that donor end. This uniquely gives the longest valid result for that interval. All of the marked sites are outside the interval because it lies in one face.

For sufficiency, the translated interval and the retained parts of the donor each inherit their adjacency conditions. In the interval's original face, only the two retained ports have a copy on the translated interval. They give exactly the two inserted crossings. The ports are nonadjacent because the intervening donor path has at least two edges and is induced. All possible conflicts with a retained vertex in the other face were marked. This accounts for every pair of sites.

The first calculation applied this rule to every interval and checked the best constructed path for every donor by pairwise Hamming distance. A separate enumeration fixed the trimmed donor first and counted consecutive runs of sites whose translated copies were available. It reproduced both maxima and the multiplicities in the table. [Enumeration](lifts.py) · [Per-donor results](lifts.json) · [Independent count](recount.json) · [Run records](runs/)

The next round allows crossings to be chosen throughout a projection of a donor, including changing its original crossings.
