# Dense linear forests in the seven-cube

An induced linear forest is a set of vertices inducing disjoint paths, including isolated vertices. Write $e(A)$ for its number of edges. Two shapes are identified under translations and coordinate permutations.

**At 56 vertices the maximum is 52 edges. All 63 maximisers consist of four paths on 14 vertices each. At 57 vertices the maximum drops to 48 edges.** The following table gives the exact maxima at every order from 55 through 64. The last column counts shapes at the maximum. Component sizes count vertices.

| Order | Edges | Component sizes | Shapes |
|---:|---:|---|---:|
| 55 | 51 | 13, 14, 14, 14 | 456 |
| 55 | 51 | 7, 14, 14, 20 | 39 |
| 55 | 51 | 4, 14, 14, 23 | 3 |
| 56 | 52 | 14, 14, 14, 14 | 63 |
| 57 | 48 | 1, 1, 2, 4, 4, 10, 10, 11, 14 | 4 |
| 57 | 48 | eight paths of order 7 and an isolate | 1 |
| 58–63 | 48 | eight paths of order 7 and the remaining sites isolated | 3, 3, 6, 3, 3, 1 respectively |
| 64 | 48 | eight paths of order 7 and eight isolates | 1 |
| 64 | 48 | sixteen paths of order 4 | 1 |

Every maximiser of order 58 through 63 can be completed to the first 64-site shape by adding isolated vertices. Only one of the five 57-site shapes has such a completion. Among the 498 maximisers of order 55, exactly 302 extend by one vertex to a maximiser of order 56. These assertions follow by enumerating deletions from the complete catalogues. To go from 56 to 55 with one fewer edge requires deleting a leaf. From 64 down to 57, preserving the edge count requires deleting an isolate.

One 56-site example, with vertices numbered by their binary addresses, has the following four components in path order.

~~~text
11 75 74 66 70  6  7  5  1  0  8 12 76 77
20 84 80 88 89 25 29 31 30 26 18 19 83 87
36 100 96 104 105 41 45 47 46 42 34 35 99 103
59 123 122 114 118 54 55 53 49 48 56 60 124 125
~~~

## Enumerating the seven-cube

The [generator](rich.hpp) uses the [four- and five-face tests](../dec12-facets/proof.cpp). Every four-face contains at most eight occupied sites, checked on all 65,536 masks. In particular every six-face has order at most 32. At order at least 28 in a six-face, a larger five-face has order 14, 15 or 16. Fix that side up to isometry and join all compatible placements of the other side. The degree test and the identity $e+c=n$ for a graph of order $n$ with $c$ components give 24,326 six-face representatives of order at least 28.

Choose a most populated six-dimensional facet $H$ of a prospective seven-cube forest of order $n$ and size $E$ in edges. Put $p=|H|$ and $r=n-p$. For $n\ge55$ one has $p\ge28$. When $p=28$ choose a facet with the most edges among those of order 28.

* If $n=56$, all fourteen facets have order 28. Each edge belongs to six of them, giving $7e(H)\ge3E$.
* If $n=55$, each direction $j$ has exactly one facet $H_j$ of order 28. Write $t_j$ for its crossing count and $d_j$ for the sum of $2-\deg(v)$ over that facet, with degrees taken in the whole forest. Then $2e(H_j)=56-t_j-d_j$. Summing over the seven directions, using $\sum_j t_j=E$ and $\sum_j d_j\le14(55-E)$, gives $14e(H)\ge13E-378$.

If the cut across $H$ has $t$ crossings, the opposite facet has at least $t$ units of unused internal degree. Hence $E\le e(H)+r+t/2$, and $t$ is bounded both by $r$ and by the number of vertices of degree at most one in $H$.

Build the opposite facet from two five-faces. If the two five-face populations of $H$ are $l,h$, the opposite populations $k,r-k$ must satisfy $r-l\le k\le h$ by maximality. Each new row has a score $s$ counting its internal edges and edges across to $H$. Let $f$ be the number of its occupied addresses with room for another neighbour. A pair of rows can add at most $s_1+s_2+\min(f_1,f_2)$ edges. The indexed product skips pairs below the requested threshold and pairs whose occupation would exceed degree two. It then tests the actual number of edges, maximality and acyclicity.

The [symmetry reduction](canon.hpp) first identifies placements under symmetries preserving $H$. For the whole seven-cube, translate an isolated vertex to zero, or a leaf when there are no isolates. Sort the coordinates by their zero-side populations and the sorted populations of pairwise zero-side intersections. Vary the origin and try all permutations within every tied group. These choices are invariant under cube isometry, and every output is an actual image. Taking the least output therefore identifies exactly the isometry classes. A separate check reconstructs each representative by comparing all unordered vertex pairs and checks degrees, edge count and absence of cycles.

## The weighted 56 + 57 split of the eight-cube

**There is no 113-vertex induced linear forest in the eight-cube with at most 13 components and a least-used coordinate dividing it into sets $A,B$ of orders 56 and 57 with $e(B)\le e(A)-6$.** The edge inequality is the case where $3e(A)+16|A|\ge3e(B)+16|B|$.

Let $t$ be the crossing count. The total number of edges is at least 100 and at most 112. Minimality gives $t\le14$ and
$e(A)+e(B)\ge100-\lfloor100/8\rfloor=88$.
Consequently $e(A)\ge47$ and $t\ge106-2e(A)$. The complete list tested at order 56 has 768,236 generated masks before symmetry reduction.

| Edges in $A$ | 47 | 48 | 49 | 50 | 51 | 52 |
|---|---:|---:|---:|---:|---:|---:|
| Shapes | 18,209 | 54,584 | 13,062 | 2,273 | 397 | 63 |

Identify both facets with the same seven-cube. In the [crossing test](overlap.hpp), $X=A\cap B$ consists of $t$ vertices of degree at most one in $A$. No two are adjacent, since that would give a square. Enumerate every such independent set in the indicated range. Put $Y=N(X)\setminus A$ and $R=Q_7\setminus(A\cup Y)$.

Each crossing has room for at most one horizontal neighbour in $B$. Discard from $Y$ any address with at least three neighbours in $X$. If $p_1$ members of $X$ have an available neighbour touching just one crossing, then
$2|B\cap Y|\le t+p_1$.
Indeed each selected address in $Y$ uses one or two distinct crossing slots and at most $p_1$ use one. Write $u$ for this upper bound rounded down and capped by the number of available addresses. In particular $|Y|\le15+2t$ is necessary since $57\le t+u+72-|Y|$.

Keep a superset $S$ of $B\cap R$, initially $R$. Every horizontal edge of $B$ outside $S$ touches $B\cap Y$, giving at most $2u$ such edges. Write $e_j$ for the edge count in direction $j$. Necessary conditions are

$$
|S|+t+u\ge57,\qquad e(A)+e(S)+2u+t\ge\max(100,8t),\qquad
\sum_j\max(0,t-e_j(A)-e_j(S))\le2u.
$$

At a vertex of degree $d\ge3$ in $S$, either delete it, losing $d$ edges, or retain it and discard all but two neighbours, losing at least $d-2$ vertices and edges. Trying every pair covers any solution keeping at most two neighbours. Skip a branch when its compulsory losses already violate a bound.

At maximum degree two in $S$, at most $|S|+t+u-57$ vertices of $S$ can still be deleted. Eliminate candidates in $Y$ whose degrees would remain too high even after those deletions, then recompute the slot bound. When at most one deletion and ten candidates remain, try all subsets of the candidates and every possible deletion at the required cardinality. Check degrees in $B$ including the crossing, all seven directional inequalities and both edge bounds. Every larger unresolved set would also count as a survivor.

Across 88,588 shapes, 947,802,003 crossing sets were tested. The neighbourhood bounds admitted 39,577,057 to the recursive test, with 137,560,172 nodes and zero survivors.

## Replay

Use a C++20 compiler with unsigned 128-bit integers. Run in this directory. No input data files are used.

~~~sh
g++ -std=c++20 -O3 -march=native profiles.cpp -o profiles
./profiles
~~~

The optional flag `--list` prints every sharp shape as the order and two unsigned decimal words. Bit $i$ in the first word marks vertex $i$, and bit $i$ in the second marks vertex $64+i$. Compile with `-DRICH_REFERENCE` to use the earlier row product without the new score index.
