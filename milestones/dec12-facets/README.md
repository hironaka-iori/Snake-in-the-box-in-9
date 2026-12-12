# Thirteen paths in the eight-cube occupy at most 114 vertices

**Theorem.** If an induced subgraph of $Q_8$ is a disjoint union of at most 13 paths, including isolated vertices, it has at most 114 vertices. Consequently **every snake in $Q_9$ has at most 227 edges**.

The [stronger 225-edge bound](SHARP.md) uses the same seven-face generator. The proof here is computer-assisted. The [enumerator](proof.cpp) and [cover test](forest.hpp) start from the four-cube and need no data files.

## From nine dimensions to eight

Take the first 228 edges of a hypothetical longer-than-227 snake. Some coordinate changes at most $\lfloor228/9\rfloor=25$ times. Removing those steps gives at most 26 runs alternating between the two facets. Each facet has at most 13 runs. Inducedness excludes all chords and all edges between distinct runs in the same facet. One facet contains at least 115 of the 229 vertices. Deleting leaves or isolated vertices until exactly 115 remain preserves the component bound. Thus it suffices to exclude the indicated eight-cube forest of order 115.

## Cut the forest in a least-used direction

Suppose this forest has $E$ edges. Since $102\le E\le114$, a coordinate with the fewest edges has $t\le\lfloor E/8\rfloor\le14$. Identify its two facets with the same seven-cube. Denote the occupied subsets by $A,B$, and write $e(S)$ and $c(S)$ for induced edges and components. Then

$$
e(A)+e(B)=E-t\ge102-\lfloor102/8\rfloor=90.
$$

The enumeration below shows that 57 vertices inducing a linear forest in $Q_7$ give at most 48 edges. Orient the cut as follows.

| Split | Choice of $A$ | Necessary $e(A)$ |
|---|---|---:|
| $58+57$ | Side of order 58 | $\ge42$ |
| $59+56$ | Side of order 59 | $\ge35$ |
| All others | Larger side, of order 60 through 64 | unrestricted |

The 56-site side has at most 55 edges by acyclicity. The maximum possible order in $Q_7$ is 64, since each four-face contains at most eight sites and we can partition into eight four-faces.

## A cover test on the complement

Set $n=|A|$, $X=A\cap B$ and $D=B\setminus A$. There is one crossing per shared address, so $|X|=t$. Every member of $X$ uses one unit of degree on the crossing and therefore has degree at most one inside $B$. Deleting all of $X$ from $B$ cannot increase the number of components. Since all crossing edges belong to a forest,

$$
|D|=115-n-t,\qquad
c(D)\le c(B)\le13-c(A)+t.
$$

In particular $t\ge c(A)+1-13$ since $B$ is nonempty. If $e(B)\le P$, then $t\ge102-e(A)-P$. We use 48 for the 57-site partner and a redundant 100 otherwise.

The search keeps a superset $S$ of $D$, initially $Q_7\setminus A$. Let $e_j$ count edges in direction $j$. For any $r\ge2$ remaining directions $J$, minimality of the cut gives

$$
(r-1)t\le\sum_{j\in J}(e_j(A)+e_j(D)).
$$

Indeed those directions must carry at least $rt$ edges together, and at most $t$ edges inside $B$ can touch $X$. This last allowance is shared across all directions. It only has to be paid once.

At the root take prefixes ordered by $e_j(A)$. To bound the contribution from $D$, sum $\min(2,\deg_{S,J}(v))$ over vertices of $S$ on one parity, using neighbours along $J$ only. Each edge of $D$ has one endpoint there. Use the smaller bound from the two parities. At subsequent nodes use $e_j(S)$ in place of $e_j(D)$ and take prefixes in increasing order of $e_j(A)+e_j(S)$. Also require $e(A)+e(S)+2t\ge102$, allowing $t$ crossing edges and $t$ edges incident to shared addresses inside $B$.

Let $u$ be the resulting integer upper bound on $t$. Prune if it is below a lower bound, or if the largest $13-c(A)+u$ components of $S$ together have fewer than $115-n-u$ vertices. Every connected component of $D$ must lie in one component of $S$, so these tests allow all possible $D$.

If $x$ has degree at least three in $S$, branch on deleting $x$ or retaining just two of its neighbours and deleting its other neighbours, for every pair. If $x\in D$, its at most two neighbours in $D$ fit in one of these pairs. Every branch strictly shrinks $S$. Once the maximum degree is at most two, apply the following test.

## How many crossings can still carry an edge?

The set $X$ is independent, since two adjacent shared addresses would give a square. Each horizontal edge of $B$ touching $X$ thus joins a crossing to $D$. For every candidate value of $t$ put

$$
b_j=e_j(A)+e_j(S),\quad
m_j=\max(0,t-b_j),\quad m=\sum_j m_j,\qquad
L=\sum_j b_j+2t-\max(102,8t).
$$

Exactly $h=|S|+t+n-115$ sites must disappear from $S$. The number of lost edges of $S$, plus the number of crossings with no horizontal edge in $B$, is at most $L$. Reject $h<0$, $L<0$ or $m>t$. At least $m_j$ crossings must have a horizontal edge in direction $j$ and at least $\max(m,t-L)$ must have one overall.

For each potential crossing $x\in A$ of degree at most one in $A$, consider using the edge to $v\in S$ in direction $j$. If $m=t$, a direction with $m_j=0$ is unavailable. Every other neighbour of $x$ in $S$ must be removed. These neighbours are independent. Count the edges incident to them by direction, subtract these counts from $b_j$ in the respective directions, and recompute $m$. Reject the choice if the required removals exceed $h$, the lost edges exceed $L$ or the new $m$ exceeds $t$. If $v$ has degree two in $S$, a further neighbour of $v$ must disappear, costing at least one more vertex and one more edge. That neighbour is distinct from the removed neighbours of $x$ by bipartiteness, and the edge lost at $v$ has not yet been counted.

Count the surviving possibilities in each direction, and count distinct $x$ overall. Reject if any original directional requirement or the total requirement is unmet. Every real horizontal continuation from a crossing would pass these tests. Even one unresolved cover at one $t$ would stop the proof. None remains.

## Generating the seven-faces

1. Test all 65,536 masks in $Q_4$ for degree at most two and the forest identity $e+c=|V|$. The largest accepted order is eight.
2. Join two four-faces to form five-faces. A join creates an edge at each common address. Check the resulting degrees and the same forest identity. For a six-face of order at least 29 the larger five-face has size 15 or 16. Fix it up to cube isometry and try every compatible placement of the other side. This yields 1,939, 198, 18 and 6 representatives at sizes 29, 30, 31 and 32. The normalisation uses translations and coordinate permutations only. Any unremoved duplicates simply repeat tests.
3. In a seven-face of order $n\ge57$ choose a most populated six-face $H$ of size $p\ge29$ and normalise it. Write its two five-face sizes as $l,h$. The opposite six-face has two five-face sizes $k,n-p-k$. Maximality of $p$ requires $n-p-l\le k\le h$. Construct both five-faces from four-faces, charging their edges to $H$ and marking sites whose degree is already two. Join them wherever neither side occupies a blocked site on the other. Check the other five coordinate cuts for maximality of $p$ and check the final forest identity.
4. The indexed join stores the incompatible rows as bit sets. The score of a row counts its internal edges and its edges to $H$. New edges between rows can use only unblocked occupied addresses. The optional direct loop tests every pair and omits both optimisations.

Before recursive search, permute and translate the six internal coordinates in all ways preserving $H$. A mask may be skipped if such an isometry decreases its opposite six-face as an unsigned integer. A least image belongs to the same catalogue. The counts retain repeated seven-faces from different choices of the marked section or its orientation. At 57 the program tests for at least 48 edges and reports any strict excess. At larger orders it reports any unresolved cover.

| Order | Masks tested | Recursive nodes | Survivors |
|---:|---:|---:|---:|
|57|32|0|0|
|58|7,330,050|29,922,760|0|
|59|16,081,488|276,776,500|0|
|60|6,123,056|1,899,696|0|
|61|705,273|406|0|
|62|66,604|7|0|
|63|4,288|0|0|
|64|134|0|0|

## Replay

Use a C++20 compiler with unsigned 128-bit integers, such as GCC or Clang, from this directory.

~~~sh
g++ -std=c++20 -O3 -march=native proof.cpp -o proof
./proof
~~~

Add `-DDIRECT` to use the slower Cartesian product. Both modes should print the table above and exit with status zero. On Windows run `.\proof.exe`. All intermediate sets are held in memory.
