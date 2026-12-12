# Thirteen paths in the eight-cube occupy at most 113 vertices

**Theorem.** Every induced linear forest in $Q_8$ on at least 114 vertices has at least 14 components. Consequently **every nine-cube snake has at most 225 edges**.

A linear forest is a disjoint union of paths. A one-vertex path counts as a component. The proof is computer-assisted, with a self-contained C++20 replay.

## The two cuts

A 226-edge prefix of any longer snake has a coordinate used at most $\lfloor226/9\rfloor=25$ times. Cutting there gives at most 26 runs, alternating between two eight-faces. No two runs in the same face can be adjacent, by inducedness. Both faces have at most 13 components. The larger has at least 114 vertices, since there are 227 altogether. Trim leaves or isolated vertices until exactly 114 remain.

Suppose such a forest exists. Put $N=114$, $C=13$. Its edge count $E$ is at least $N-C=101$. Cut in a least-used direction, with $t$ edges, and write $A,B$ for the two occupied sets in the same seven-bit address space. Thus

$$
t\le\lfloor E/8\rfloor\le14,\qquad
e(A)+e(B)=E-t\ge\lceil7\cdot101/8\rceil=89.
$$

Here $e$ counts induced edges. Take $A$ to be the larger side and put $n=|A|$. Each four-face holds at most eight sites by enumeration, so $57\le n\le64$. If $n=57$, take the side with more edges, breaking ties arbitrarily. It has at least 45 edges. If $n=58$, then $B$ has at most 55 edges by acyclicity, giving at least 34 in $A$. Test all larger orders without an edge threshold.

The [seven-face enumeration](README.md#generating-the-seven-faces) generates the required $A$ up to isometries. The first search uses [the complement bounds and the horizontal edge test](README.md#a-cover-test-on-the-complement) with 115 replaced by $N$ and 102 by $N-C$. The upper bound on $e(B)$ is $N-n-1$, also capped at $e(A)$ in the balanced case.

## Reducing the number of covers

Write $X=A\cap B$ and $D=B\setminus A$. A shared address corresponds to one crossing, so $|X|=t$. Each crossing has at most one horizontal neighbour in each half. Adjacent crossings form a square, hence $X$ is independent. We maintain a cover $S\supseteq D$ and a set of compulsory sites $P\subseteq D$.

* Reject degree three in $P$. Remove from $S\setminus P$ any neighbour of a site already of degree two in $P$.
* Temporarily delete high-degree sites of $S$ until a set $F$ of maximum degree two remains. Let $h=|S\setminus F|$. At most $2h$ edges of $D$ are lost, even when counting several directions together. Add this allowance once to each directional sum computed on $F$. In particular, for any $r$ horizontal directions $J$,

$$
(r-1)t \le 2h+\sum_{j\in J}\big(e_j(A)+e_j(F)\big),\qquad
N-C\le e(A)+e(F)+2h+2t.
$$

* If $u$ is the resulting upper bound on $t$, then $D\cap F$ has at least $N-n-u-h$ sites and at most $C-c(A)+u+h$ components. Indeed, $c(D)\le C-c(A)+t$ and deleting a site of a path increases the component count by at most one. Test the sum of the largest possible component sizes of $F$.
* Branch at the first temporarily deleted site $v$. Either it is absent, or it is compulsory and at most two of its neighbours are present. Pad its actual neighbour set to size two using the largest unused neighbour indices. Enumerate every such pair, deleting all other neighbours. If the larger index in a pair is below the maximum, both members are compulsory. If it is the maximum and its partner is below the second largest, the partner is compulsory. In all cases preserve $P$.
* When the cover has maximum degree two, apply the horizontal edge test. If a cover remains possible or the search exceeds 450,000 nodes on one $A$, **reconsider the entire $A$** in the second search. This cutoff transfers work and never discards a case.

## Enumerating crossing sets

The [second search](crossings.hpp) starts afresh for each transferred $A$. Enumerate every independent $X$ of the admissible size range among sites of degree at most one in $A$. Set

$$
Y=N_{Q_7}(X)\setminus A,\qquad R=Q_7\setminus(A\cup Y),\qquad W=B\cap Y.
$$

Each member of $W$ touches one or two sites in $X$, and their sets of neighbours in $X$ are disjoint. In particular $|W|\le t$. The size of $B$ requires $|Y|\le128-N+2t$. When building $X$, the neighbourhood only grows, so the same test with the upper bound on $t$ is safe for partial sets.

At most $s$ members of $W$ can have a single neighbour in $X$, where $s$ counts distinct crossings having a candidate single neighbour. Hence $2|W|\le t+s$. Denote by $u$ the resulting upper bound on $|W|$, also capped by the total number of candidates.

Start a second cover $R'$ at $R$, containing $B\cap R$. At most $d=|R'|+t+u-|B|$ sites can be deleted from this cover. Every horizontal edge of $B$ outside the covered part touches $W$, accounting for at most $2u$ edges. With $b_j=e_j(A)+e_j(R')$, require

$$
d\ge0,\qquad L=\sum_j b_j+2u+t-\max(N-C,8t)\ge0,\qquad
\sum_j\max(0,t-b_j)\le2u.
$$

The edge loss in $R'$ from further deletions cannot exceed $L$. At a site of degree $k\ge3$, deleting the site costs one vertex and $k$ edges. Keeping the site and retaining a pair of neighbours costs at least $k-2$ vertices and $k-2$ edges. Try both types whenever the corresponding budgets allow them.

At maximum degree two in $R'$, discard candidates in $Y$ with $i\in\{1,2\}$ neighbours in $X$ and more than $d+2-i$ neighbours in $R'$. Even deleting $d$ sites would leave too many neighbours. Recompute the bounds on $|W|$ and enumerate each possible $W$, requiring disjoint neighbourhoods in $X$.

Finally start at $X\cup W\cup R'$. Any excess degree (above one at a crossing, above two elsewhere) requires deleting the offending site or one of its neighbours in $R'$. Try each option until the remaining deletion budget is exhausted or all degrees are acceptable. Throughout, reject insufficient edges in total or in any direction. If all degree and edge conditions pass, report the case as unresolved even if the set still has excess vertices or contains cycles. No such case survived.

## Replay

From this directory run

~~~sh
g++ -std=c++20 -O3 -march=native sharp.cpp -o sharp
./sharp 114
~~~

The four optional arguments after the order are the first and last seven-face sizes, then the first and last six-face indices, all inclusive and one-based. For example, `./sharp 114 58 58 7 24` runs the middle part of the 58-site row. All indices 1 through 2,161 are required across the replays. A positive survivor count returns a nonzero exit status. No intermediate catalogues are written.

| $n$ | Masks | First-search nodes | Second searches | Crossing sets tested | Unresolved |
|---:|---:|---:|---:|---:|---:|
|57|152,330|51,575,289|129|24,139,365|0|
|58|120,153,826|4,859,594,518|218|2,084,272,169|0|
|59|46,925,637|40,177,288|0|0|0|
|60|6,123,056|158,252|0|0|0|
|61|705,273|174|0|0|0|
|62|66,604|7|0|0|0|
|63|4,288|0|0|0|0|
|64|134|0|0|0|0|

For the 58-site row the first search covered index ranges 1–6, 7–24 and 25–2,161. They passed 4, 67 and 147 masks respectively to the second search. The executable combines both searches in memory.
