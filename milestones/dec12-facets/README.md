# Thirteen paths in the eight-cube occupy at most 115 vertices

**Theorem.** If an induced subgraph of $Q_8$ is a disjoint union of at most 13 paths, including isolated vertices, it has at most 115 vertices. Consequently **every snake in $Q_9$ has at most 229 edges**.

The proof is computer-assisted. The [enumerator](proof.cpp) and [cover test](forest.hpp) start from the four-cube and need no data files.

## From nine dimensions to eight

Take the first 230 edges of a hypothetical longer-than-229 snake. Some coordinate changes at most $\lfloor230/9\rfloor=25$ times. Removing those steps gives at most 26 runs alternating between the two facets. Each facet has at most 13 runs. Inducedness excludes all chords and all edges between distinct runs in the same facet. One facet contains at least 116 of the 231 vertices. Deleting leaves or isolated vertices until exactly 116 remain preserves the component bound. Thus it suffices to exclude the indicated eight-cube forest of order 116.

## Cut the forest in a least-used direction

Suppose this forest has $E$ edges. Since $103\le E\le115$, a coordinate with the fewest edges has $t\le\lfloor E/8\rfloor\le14$. Identify its two facets with the same seven-cube. Denote the occupied subsets by $A,B$, and write $e(S)$ and $c(S)$ for induced edges and components. Then

$$
e(A)+e(B)=E-t\ge103-\lfloor103/8\rfloor=91.
$$

The enumeration below shows that 57 vertices inducing a linear forest in $Q_7$ give at most 48 edges. Orient the cut as follows.

| Split | Choice of $A$ | Necessary $e(A)$ |
|---|---|---:|
| $58+58$ | Side with more edges, either in a tie | $\ge46$ |
| $59+57$ | Side of order 59 | $\ge43$ |
| All others | Larger side, of order 60 through 64 | unrestricted |

The maximum possible order in $Q_7$ is 64, since each four-face contains at most eight sites and we can partition into eight four-faces.

## A cover test on the complement

Set $n=|A|$, $X=A\cap B$ and $D=B\setminus A$. There is one crossing per shared address, so $|X|=t$. Every member of $X$ uses one unit of degree on the crossing and therefore has degree at most one inside $B$. Deleting all of $X$ from $B$ cannot increase the number of components. Since all crossing edges belong to a forest,

$$
|D|=116-n-t,\qquad
c(D)\le c(B)\le13-c(A)+t.
$$

In particular $t\ge c(A)+1-13$ since $B$ is nonempty. If $e(B)\le P$, then $t\ge103-e(A)-P$. We use $P=e(A)$ for the equal split, 48 for the 57-site partner and a redundant 100 otherwise.

The search keeps a superset $S$ of $D$, initially $Q_7\setminus A$. Let $e_j$ count edges in direction $j$. For any $r\ge2$ remaining directions $J$, minimality of the cut gives

$$
(r-1)t\le\sum_{j\in J}(e_j(A)+e_j(D)).
$$

Indeed those directions must carry at least $rt$ edges together, and at most $t$ edges inside $B$ can touch $X$. This last allowance is shared across all directions. It only has to be paid once.

At the root take prefixes ordered by $e_j(A)$. To bound the contribution from $D$, sum $\min(2,\deg_{S,J}(v))$ over vertices of $S$ on one parity, using neighbours along $J$ only. Each edge of $D$ has one endpoint there. Use the smaller bound from the two parities. At subsequent nodes use $e_j(S)$ in place of $e_j(D)$ and take prefixes in increasing order of $e_j(A)+e_j(S)$. Also require $e(A)+e(S)+2t\ge103$, allowing $t$ crossing edges and $t$ edges incident to shared addresses inside $B$.

Let $u$ be the resulting integer upper bound on $t$. Prune if it is below a lower bound, or if the largest $13-c(A)+u$ components of $S$ together have fewer than $116-n-u$ vertices. Every connected component of $D$ must lie in one component of $S$, so these tests allow all possible $D$.

If $x$ has degree at least three in $S$, branch on deleting $x$ or retaining just two of its neighbours and deleting its other neighbours, for every pair. If $x\in D$, its at most two neighbours in $D$ fit in one of these pairs. Every branch strictly shrinks $S$. Any surviving set of maximum degree at most two would count as unresolved, even if it had cycles. The search leaves none.

## Generating the seven-faces

1. Test all 65,536 masks in $Q_4$ for degree at most two and the forest identity $e+c=|V|$. The largest accepted order is eight.
2. Join two four-faces to form five-faces. A join creates an edge at each common address. Check the resulting degrees and the same forest identity. For a six-face of order at least 29 the larger five-face has size 15 or 16. Fix it up to cube isometry and try every compatible placement of the other side. This yields 1,939, 198, 18 and 6 representatives at sizes 29, 30, 31 and 32. The normalisation uses translations and coordinate permutations only. Any unremoved duplicates simply repeat tests.
3. In a seven-face of order $n\ge57$ choose a most populated six-face $H$ of size $p\ge29$ and normalise it. Write its two five-face sizes as $l,h$. The opposite six-face has two five-face sizes $k,n-p-k$. Maximality of $p$ requires $n-p-l\le k\le h$. Construct both five-faces from four-faces, charging their edges to $H$ and marking sites whose degree is already two. Join them wherever neither side occupies a blocked site on the other. Check the other five coordinate cuts for maximality of $p$ and check the final forest identity.
4. The indexed join stores the incompatible rows as bit sets. The score of a row counts its internal edges and its edges to $H$. New edges between rows can use only unblocked occupied addresses. The optional direct loop tests every pair and omits both optimisations.

The counts retain repeated seven-faces from different choices of the marked section or its orientation. At 57 the program tests for at least 48 edges and reports any strict excess. At larger orders it reports any unresolved cover.

| Order | Masks tested | Recursive nodes | Survivors |
|---:|---:|---:|---:|
|57|32|0|0|
|58|16,382|5,173,348|0|
|59|1,216,270|4,656|0|
|60|6,123,056|38,852,280|0|
|61|705,273|24,166|0|
|62|66,604|125|0|
|63|4,288|0|0|
|64|134|0|0|

## Replay

Use a C++20 compiler with unsigned 128-bit integers, such as GCC or Clang, from this directory.

~~~sh
g++ -std=c++20 -O3 -march=native proof.cpp -o proof
./proof
~~~

Add `-DDIRECT` to use the slower Cartesian product. Both modes should print the table above and exit with status zero. On Windows run `.\proof.exe`. All intermediate sets are held in memory.
