# Independent two-ended enumeration

The middle is generated using the directed first-use overlap automaton from Round 300. A continuation either names a coordinate present in the suffix or takes an axis absent from the suffix. The latter case includes already used axes and, where possible, one first use. The program fixes a canonical direction at each complete middle and permits all nine labelled coordinates on both free ends. [Local-word engine](../../300-recutting-188/arms/Stitched.cs) · [Replay and comparison](replay.py)

For a current path with tips $u,v$, keep the closed neighbourhood of all vertices except $u$ in one set, and the analogous set omitting $v$ in the other. A neighbour of $u$ is a legal addition precisely when it is outside the first set. After adding it, the old tip's closed neighbourhood enters the first set and the new vertex's closed neighbourhood enters the second. The symmetric rule applies at $v$. Each set occupies eight 64-bit words. [Two-ended search](Balanced.cs)

From the marked middle, extend left and right alternately for as many pairs as possible. At each balanced state count the path itself, try every positive extension on the left alone, and try every positive extension on the right alone. For an extension using $a$ left and $b$ right edges this gives exactly one history: add $\min(a,b)$ pairs followed by $|a-b|$ moves on the longer side. Every prefix of the intended final induced path is an admissible intermediate. The two-ended enumeration is therefore exhaustive and counts each labelled placement once for its marked representative. At target length it compares every allocation of edges between the tails with the primary search. Every surviving word of at least 191 edges is also reconstructed and checked against all its vertex pairs and every local window of a qualifying middle.

## Consequence for longer windows

Suppose a 192-edge snake existed. Call a $k$-edge window missing if its shape does not occur anywhere in the archive of 191-edge donors. For every $15\leq k\leq192$, at least

$$
\min(k-14,43,193-k)
$$

of its $193-k$ windows would be missing. Indeed, the complete 150-edge exclusion limits each run of consecutive recognised 15-edge windows to 135 positions. There are 178 positions in total and at least one is missing. Set $d=k-15$. A recognised $k$-edge window needs $d+1$ consecutive recognised 15-edge windows. A run of length $r$ supplies at most $\max(0,r-d)$ such starts. With at most 177 recognised positions and a cap of 135 per run, concentrating positions into two runs of lengths 135 and 42 maximises this sum. Subtracting their contribution from $193-k$ gives the displayed lower bound.

There must also be a run of at least $\min(k-14,22,193-k)$ consecutive missing $k$-edge windows. Take the middle of 150 edges beginning at offset 21. It contains a missing 15-edge window with starting offset $j$ between 21 and 156 inclusive. Every $k$-edge window whose start lies from $\max(0,j-d)$ through $\min(j,192-k)$ contains the same missing segment. The number of consecutive starts in this interval is at least the stated bound.
