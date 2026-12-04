# Regrowing and reorienting the ends of reconstructed snakes

Begin with the distinct 190- and 191-edge shapes from the full endpoint enumeration on the 1,495 longest inverse donors in Round 315. At each move delete one endpoint, add one cube neighbour at either endpoint, or rotate one terminal arm about one of its vertices by exchanging two coordinates relative to that vertex. The rotation may change arbitrarily many vertices. Impose a lower limit on the length at every intermediate stage. Multiple moves may use different cuts and different coordinates. The length of a path counts its edges. [Source constructions](../315-rebuilding-inverse-donors/README.md) · [Recovering their high-length shapes](harvest.py)

## Exact reachable sets

**Starting from any of the 1,173 archived paths of 190 or 191 edges, reaching a 192-edge snake by these moves requires some intermediate path with at most 183 edges.** The entire reachable graph at floor 184 contains exactly 46,129 shapes. At lengths 190 and 191 it consists of precisely the starting archive. The same intermediate-length requirement therefore holds for reaching any new 190- or 191-edge shape. The floor counts every individual deletion even when several consecutive deletions form a longer edit. [Complete archive enumeration](bank-floor184-limit100000.json) · [Parent moves and canonical paths](bank-floor184-limit100000.txt.gz)

| Starting shapes | Minimum intermediate length | Reachable shapes | At 190 edges | At 191 edges | Greatest length |
|---|---:|---:|---:|---:|---:|
| All 1,173 archived 190- and 191-edge snakes | 184 | 46,129 | 1,042 | 131 | 191 |
| All 782 distinct high-length constructions recovered in Round 315 | 185 | 28,090 | 840 | 110 | 191 |
| The four 191-edge snakes in the smaller archive family | 185 | 158 | 10 | 4 | 191 |
| The same four | 180 | 1,768 | 10 | 4 | 191 |

Every row completed below its enumeration limit. The 782 recovered shapes comprise 689 of length 190 and 93 of length 191. In their closure all shapes of at least 190 edges belong to the archive. The smaller family can reach only its original four 191-edge shapes even after regrowing and pivoting through lengths down to 180. Therefore reaching a different 191-edge snake from that family requires an intermediate path of at most 179 edges. The results do not give an attaining sequence at either necessary depth. [Recovered-shape closure](harvest-floor185-limit50000.json) · [Small family at 185](small-family-floor185-limit50000.json) · [Small family at 180](small-family-floor180-limit20000.json)

Starting from the optimal eight-cube snake with a 95-edge floor gives thirteen reachable shapes of lengths 95 through 98. In the five-cube an independent implementation enumerated both endpoint operations and every literal suffix transposition at every interior vertex, checking all pairwise distances from scratch. Starting from a 13-edge path and keeping length at least eleven, the implementations give identical sets of 60 shapes. [Eight-cube closure](eight-floor95-limit10000.json) · [Five-cube literal enumeration](five.py) · [Independent five-cube counts](five-literal.json)

A single signed coordinate transposition obeys a stronger sitewise restriction regardless of the number of pieces that move. Independently keeping or transposing each of the 192 sites of an archived record, with distinct images, preserves at least 149 sites in some placement of the donor. At least 19 further sites must therefore be lost to make a cross-family transfer. Starting in the smaller family the corresponding number is at least 20. [Orbit averaging theorem and finite census](overlap.md)

## Recognising an admissible rotation

Let the snake be $p_0,\ldots,p_L$. Choose coordinates $a,b$, write $S$ for their transposition, and choose an interior pivot $p_k$. Keep the prefix through $p_k$ and replace every subsequent $p_j$ by
$$
T(p_j)=p_k\mathbin{\oplus} S(p_j\mathbin{\oplus}p_k).
$$
This isometry fixes $p_k$. Each of the prefix and suffix retains its induced adjacencies, and the edge from the pivot to the first transformed vertex is present. The whole path is induced precisely if there is no $i\le k<j$ with $j\ge i+2$ and $d(p_i,T(p_j))\le1$. Reversal and applying $T$ to the entire cube exchange prefix and suffix roles, so one orientation suffices.

For a given coordinate pair there are just two possible isometries, because $p_k\oplus S(p_k)$ is either zero or the vector with ones precisely in coordinates $a,b$. Fix one, and look up the smallest $i$ for which $p_i$ occurs in the closed neighbourhood of $T(p_j)$. If $i\le j-2$, prohibit the entire cut range $i,\ldots,j-1$. All further offending $i'$ at that $j$ prohibit subintervals of the same range. Accumulating these ranges and considering only fixed pivots gives exactly the valid cuts. If the prefix uses neither exchanged axis, the transformed path is equivalent to applying $T$ to the whole snake. If the suffix uses neither axis, the vertex sequence is unchanged. These cases add no new shape. [Rotation and end traversal](Regrow.cs)

Appending $x$ to a tip preserves inducedness precisely when $x$ is a new vertex with that tip as its only selected neighbour. Deleting either end preserves inducedness. The graph of these moves at a given length floor is undirected since a transposition about a given pivot is an involution. Each visited path is represented by its coordinate step sequence after relabelling the first occurrences in order. The lexicographically smaller of the forward and reversed sequences is the key. Equality of keys is equivalent to cube isometry and reversal. Both ends and all pairs of coordinates being considered, the set of reachable shapes is invariant under this choice of representative. A completed traversal therefore covers every finite sequence of allowed moves. Each output line records a parent index, the attaining move and the complete canonical step sequence. [Donor reader and certificates](regrow.py)
