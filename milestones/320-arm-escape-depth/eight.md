# How far eleven 96-edge snakes lie from the 98-edge snake

In the eight-dimensional cube, move from Carlson's 98-edge snake by deleting or extending an endpoint or by exchanging two coordinate directions on one side of a fixed vertex. A floor is a lower bound on the length after every individual move. Identify paths under cube isometries and reversal. Let $F$ be the greatest attainable floor for reaching a specified 96-edge snake from Carlson's path. The identifiers are those of the [eleven reference donors](../248-rooted-arm-capacity/parents.json).

| Reference donors | Constructed floor | Upper bound for $F$ | How the upper bound follows |
|---|---:|---:|---|
| 15, 16, 17 | 96 | 96 | Each is one of the three consecutive 96-edge subpaths of Carlson's snake. |
| 901 | 96 | 96 | From the middle of those three subpaths, apply one arm exchange. |
| 30 | 57 | 85 | The entire component from donor 30 at floor 86 contains 8,171 shapes and omits Carlson's snake. |
| 49, 59, 69, 73 | 57 | 86 | The entire component from Carlson at floor 87 omits all four. |
| 99, 114 | 51 | 83 | Their components at floor 84 have 3,060 and 2,900 shapes, respectively, and omit Carlson's snake. |

At floor 96, Carlson's component contains one 98-edge shape, three 97-edge shapes and the four 96-edge shapes in the first two rows. For floors from 95 down to 87, its complete component contains 13, 19, 26, 34, 47, 85, 157, 451 and 5,872 shapes, respectively. At floor 87 these include nine 96-edge shapes, of which four belong to the reference set. At floor 86 a partial traversal reached 470,000 shapes, including 28 of length 96. Four of those 28 belong to the reference set. The partial traversal supplies witnesses only. The independent donor-side completions in the table establish the stronger upper bounds. [Carlson's component sizes and routes](eight-reference-thresholds.json) · [Donor-side results at 86](eight-meet-floor86-limit90000.json), [85](eight-meet-floor85-limit110000.json) and [84](eight-meet-floor84-limit110000.json)

## Moving between two arms by endpoint operations

Take two ordered induced paths in the same cube. Choose a root and one direction along each path. Translate and permute the target coordinates so that the roots coincide. Denote the two rooted arms by $A=(r,a_1,\ldots,a_s)$ and $B=(r,b_1,\ldots,b_t)$. First trim the unused end of the source path to reach $A$. Then shorten $A$ from its free end and grow $B$ from its free end. Once $B$ is complete, remove the remaining sites of $A$ and regrow the discarded part of the target. For a fixed placement this model permits any interleaving of the deletions and additions in the middle stage.

For $1\le j\le t$, define $g(j)$ to be the largest $i\in\{0,\dots,s\}$ such that the two prefixes of lengths $i$ and $j$ together form an induced path through $r$. Equivalently, each of $a_1,\dots,a_i$ must be at Hamming distance at least two from each of $b_1,\dots,b_j$. The roots are already identified, and each arm is itself induced. Then the greatest possible floor for this placement is

$$
\min\!\left(s,\ t,\ \min_{1\le j\le t}\{g(j)+j-1\}\right).
$$

Immediately before adding $b_j$, the retained part of $A$ can have at most $g(j)$ edges, so its current total length is at most $g(j)+j-1$. The initial and final single arms give bounds $s$ and $t$. Conversely, $g(j)$ is non-increasing. Before adding $b_j$, trim $A$ to exactly $g(j)$ edges. The resulting path is induced at every step and attains the displayed bound. This proof holds in every dimension.

The same sequence attains the greatest possible length at each mixed stage. Immediately after adding $b_j$ it contains exactly $g(j)+j$ edges, and no induced path with that target prefix and the prescribed source arm can contain more. Consequently, for placements in nine dimensions this construction gives a 192-edge path precisely when $g(j)+j\ge192$ for some $j$, assuming both input paths have at most 191 edges. The applicable witness is the source prefix of length $g(j)$ in reverse order, followed by the target prefix of length $j$, with their common root written once.

For each of the seven references in the last three rows, enumeration covered every pair of roots, both choices of arm direction, and all $8!$ relative axis permutations. The root positions fix the translation. The best floor in this single-transfer model is exactly 57 for donors 30, 49, 59, 69 and 73, and exactly 51 for donors 99 and 114. The replay checks inducedness after each target extension and records the number of end deletions preceding it. End deletions preserve inducedness. Alternative sequences using several transfers or arm exchanges may improve these lower bounds. [Enumeration](Handover.cs) · [Certificate replay](handover.py) · [First 4,032 permutations](eight-handover-0-4032.json) · [Remaining 36,288 permutations](eight-handover-4032-40320.json)

For comparison, the best floor for these same seven donors obtained by chaining shared intervals through the 237 Round 253 high-length paths is 20 in each case. This follows from the archived complete pairwise common-interval matrix. For each step, a common interval can be reached by end deletions and the next path can be grown from its other ends. [Widest-path calculation](bridges.py) · [Window isometries](eight-overlap-routes.json)

The partial floor-86 traversal is preserved as 339,721 bytes of parent moves. To recover the chronological ledger used by the donor-side searches, run the following command in this milestone directory. The output digest is the SHA-256 digest of all reconstructed words with LF line endings. [Compact move record](eight-floor86-incremental.moves.gz) · [Digest](eight-floor86-incremental.digest.json)

```text
python moves.py restore-ledger eight-floor86-incremental.moves.gz eight-floor86-incremental.txt.gz
```
