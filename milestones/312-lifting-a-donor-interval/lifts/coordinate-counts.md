# What can two vertex changes do to the coordinate counts?

**Proposition.** Let $W=(w_0,\ldots,w_L)$ be any walk of a cube, and let $P$ be an induced path of the same length. If the sequences differ only at internal positions and every block of consecutive differences has at most two positions, then every coordinate occurs equally often among the steps of $W$ and of $P$. There is no restriction on the number of separate blocks. The starting walk may repeat vertices or have chords.

**Proof.** An isolated changed position lies between two fixed vertices joined by two steps in $P$. The fixed vertices are distinct and at even Hamming distance at most two, so their distance is two. Two consecutive changed positions lie between two fixed vertices three steps apart along $P$. The distance of those vertices is odd and at most three. Distance one would be a chord, so their distance is three. In each case the old and new segments are shortest paths between the same endpoints. Both use exactly the coordinates on which those endpoints differ, once each. Segments meeting only at a fixed endpoint have disjoint sets of step positions. Summing over the changed segments proves the claim.

For an interval lift of a donor $D$ in coordinate $e$, the initial walk adds exactly two $e$-steps and preserves every donor step. Consequently every successful repair with at most two internal changes has precisely the step counts of $D$ with two added to coordinate $e$. If one or both ends can also change and there are at most two changes in total, the internal blocks still preserve their counts. Only the terminal blocks can alter them. These blocks contain at most two steps in total, so the final multiset can differ by at most two substituted step labels. [Interval and repair definition](README.md)

Three adjacent internal changes can alter the counts even with both ends fixed. In $Q_4$ the following two induced paths share their endpoints:

$$
\begin{aligned}
0000&\to1000\to1100\to1110\to0110,\\
0000&\to0001\to0101\to0111\to0110.
\end{aligned}
$$

Each nonconsecutive pair has distance two or three. The first and fourth coordinates exchange their two occurrences when the three internal vertices change. Thus two is the greatest block size for which the proposition holds in all cubes.

## Longer blocks of changes

Suppose a maximal block contains $t$ changed internal positions. Let $m=t+1$ be the number of steps between the two fixed endpoints, and let $h$ be their Hamming distance. Each of the $h$ differing coordinates occurs an odd number of times and every other coordinate occurs an even number of times. After setting aside one occurrence for each differing coordinate, the remaining $(m-h)/2$ pairs of steps can be distributed among the coordinates. Hence the old and new frequency vectors on the block differ in sum of absolute values by at most $2(m-h)$. At most $(m-h)/2$ pairs of occurrences can transfer from one axis to another.

In an induced output, nonconsecutive fixed endpoints are different and nonadjacent. Therefore $h\ge2$ for even $m$ and $h\ge3$ for odd $m$. At most $\lfloor(t-1)/2\rfloor$ pairs of occurrences can move within this block. With both global endpoints fixed, write $f_j$ and $g_j$ for the original and final numbers of steps on coordinate $j$. If these frequencies differ, the number of changed internal positions is at least

$$
1+\frac12\sum_j |f_j-g_j|.
$$

Indeed each transferred pair contributes at most four to the sum, and every block transferring $r>0$ pairs needs at least $2r+1$ changed positions. Adding the estimates for those blocks proves the inequality even when transfers from different blocks cancel. The two four-cube paths above attain equality.
