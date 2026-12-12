# The densest 112-vertex linear forests in the eight-cube

**Theorem.** An induced linear forest on 112 vertices of $Q_8$ has at most **104 edges**. Equality holds in exactly **1,173 isometry classes**. Every maximiser is a union of eight paths of order 14.

A direction is unused when the forest has no edge in that direction. Fixing all unused coordinates partitions the forest into smaller cubes.

| Unused directions | Occupation in each smaller cube | Classes |
|---:|---|---:|
| 3 | One path of order 14 in each of eight five-cubes | 1,158 |
| 2 | Two paths of order 14 in each of four six-cubes | 15 |

Indeed, a five-cube contains at most 16 occupied sites and a six-cube at most 32, by partitioning into four-cubes. Since a component stays in one smaller cube, the indicated numbers of components are forced.

## Choosing a cut

Let $E\ge104$ be the number of edges. A least-used coordinate has $t\le\lfloor E/8\rfloor\le13$ edges because $E\le111$. Identify its two sides with copies of $Q_7$ and write $A,B$ for the occupied sets. The [larger-side computation](../dec12-facets/EIGHT.md) excludes every split with more than 56 sites on either side.

In the remaining $56+56$ case choose $e=e(A)\ge e(B)$. Then $2e\ge E-t\ge91$, so $e\ge46$. The [seven-cube enumeration](README.md) gives $e\le52$ and generates all the necessary choices of $A$ up to translation and coordinate permutation. A fixed choice of $A$ is tested against all labelled placements of $B$.

Write $e_j(S)$ for the edge count in direction $j$. More generally, for an edge threshold $L$ the [pair search](pairs.hpp) requires

$$
t\ge\max(0,L-2e,2(L-56-e)),\qquad
t\le\min\left(13,\frac{2e}{7},\frac{2(56+e)}{15},\min_j\frac{2e-e_j(A)}{6}\right).
$$

The $t$ shared addresses use one degree slot each on the $B$ side, so $e(B)\le56-t/2$. Apply $E=e+e(B)+t\ge\max(L,8t)$ with this bound and with $e(B)\le e$. For the last bound the six remaining horizontal directions other than $j$ carry at least $6t$ edges together.

## Enumerating the partner exactly

Let $X=A\cap B$. This is an independent $t$-set of vertices of degree at most one in $A$, since adjacent crossings would form a square. Enumerate all such sets. Put $Y=N(X)\setminus A$ and $R=Q_7\setminus(A\cup Y)$. Each crossing can be adjacent to at most one selected site of $Y$ on the $B$ side. A site with three or more neighbours in $X$ is unusable.

Suppose $p$ crossings have at least one available neighbour in $Y$ touching just one crossing. If $W=B\cap Y$, at most $p$ members of $W$ use one crossing slot and the rest use two. Thus $|W|\le(t+p)/2$. Bound $|W|$ by the smaller of this rounded-down quantity and the number of available sites, calling the result $u$. Since $u\le t$ and $56\le|R|+t+u$, reject $|Y|>16+2t$.

Keep a superset $S$ of $B\cap R$, initially $R$. Each horizontal edge of $B$ not internal to $S$ touches $W$, so at most $2u$ such edges are possible. Define

$$
d=|S|+t+u-56,\quad b=\max(L,8t)-t-e,\quad s=e(S)+2u-b.
$$

At most $d$ vertices and at most $s$ edges may be lost from $S$. Reject negative budgets or $\sum_j\max(0,t-e_j(A)-e_j(S))>2u$.

Two additional bounds apply while some degree in $S$ exceeds two.

* On either parity, the sum of $\min(2,\deg_S(v))$ is an upper bound on the retained internal edges. Each such edge uses one vertex of each parity.
* Put $H=\sum_{v\in S}\max(0,\deg_S(v)-2)$. Losing one edge reduces $H$ by at most two. Deleting a vertex of degree $k\ge2$ reduces it by at most $(k-2)+k$, and deleting one of smaller degree reduces it by at most one. With maximum degree $\Delta$ and $m$ sites of degree at least four, we need $H\le2s$ and $H\le4d+2(\Delta-3)\min(d,m)$. Degrees never increase under deletion.

At a vertex of degree above two, either delete it or retain it with at most two neighbours. To avoid repeats, keep track of mandatory sites. After including any mandatory neighbours, complete the retained neighbour set to two by adding the greatest missing optional addresses. For each possible completed pair delete every other neighbour, and make mandatory each chosen address smaller than any omitted neighbour. The other chosen addresses remain optional. Every actual retained subset has exactly one such completion. Skip a branch when its mandatory losses exceed a budget.

Once $S$ has maximum degree two, a candidate $y\in Y$ with $q$ neighbours in $X$ needs at most $2-q$ retained neighbours in $S$. Exclude $y$ if it already exceeds this among the mandatory sites or still would after $d$ removals. Recompute $u$ and try all subsets $W$ respecting its bound and the crossing slots. Start with $B=X\cup W\cup S$ and keep $X,W$ mandatory. Enforce degree two by the same branching rule, allowing only one horizontal neighbour at a crossing. Delete further optional vertices in increasing order to reach 56 sites. Throughout, check the lower edge bound $b$ and all seven directional inequalities. At maximum degree two each further removal can cost at most two edges, so also prune when $e(B)$ cannot drop to $e$.

At the required cardinality check $e(B)\le e$ and remove every component reachable from a vertex of degree at most one in the joint graph. The remainder is exactly the union of cycles. With no crossings the $A$ side is already known to be acyclic.

## Classification and cross-check

At $L=104$, the generator yields 1,039,496 masks before symmetry reduction.

| $e(A)$ | 46 | 47 | 48 | 49 | 50 | 51 | 52 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Shapes | 15,626 | 18,209 | 54,584 | 13,062 | 2,273 | 397 | 63 |

The search examines 1,797,480,570 crossing sets. Of these, 257,360,553 pass the neighbourhood bounds, yielding 343,068,321 search nodes on $S$. There are 127,294 degree-feasible pairs and 8,224 forests. All forests have $t=0$, $E=104$ and $e(A)=e(B)=52$. Thus the [seven-cube component classification](README.md) gives eight paths of order 14.

The [replay](sharp8.cpp) independently constructs the full set of extremal pairs from the 63 seven-cube maximisers. For each possible $A$, try every coordinate permutation and every translation of each maximiser as $B$, keeping exactly disjoint pairs. The program checks set equality with the 8,224 outputs above.

For [isometry reduction](shape8.hpp), translate a leaf to the origin and follow its path. Number the directions encountered in order of first appearance. Try all orderings of the unused directions of that path and all 16 choices of leaf. Take the least resulting four-word image. An isometry induces a bijection of the choices and preserves their resulting images, and every candidate is an actual image of the input. Hence equal keys correspond exactly to isometric forests.

## Replay

Compile in this directory with C++20 and unsigned 128-bit integers. The calculation takes no input files.

~~~sh
g++ -std=c++20 -O3 -march=native sharp8.cpp -o sharp8
./sharp8
~~~

The optional flag `--list` prints one representative of each class. In word $i$ starting at zero, bit $j$ represents vertex $64i+j$. For the other half of the proof run the [larger-side check](../dec12-facets/EIGHT.md).
