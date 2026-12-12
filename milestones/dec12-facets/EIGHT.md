# The unbalanced cuts at 112 vertices and 104 edges

**Lemma.** Let $H$ be an induced linear forest in the eight-cube on 112 vertices with at least 104 edges. Every least-used coordinate splits its vertices into $56+56$. The [balanced case and classification](../dec12-global/SHARP8.md) give 1,173 classes attaining 104 edges.

Write $E$ for the number of edges and $C=8$ for the upper bound on the number of components. On cutting in a least-used coordinate with $t$ edges, the two layers $A,B$ satisfy

$$
t\le\lfloor E/8\rfloor\le13,\qquad
e_A+e_B\ge\lceil7E/8\rceil\ge91.
$$

Each crossing uses a unit of the missing degree in each layer. The missing degree in $B$ is $2|B|-2e_B=2c_B$. Since $c_A+c_B-t=112-E\le8$,

$$
t\le 2c_B,\qquad 2c_A\le 16+t\le29.
$$

Thus $c_A\le14$. An unbalanced cut has a larger side $A$ with $57\le n=|A|\le64$. It has at least $n-14$ edges. Take $P=51$ for the 55-site partner by the [seven-cube classification](../dec12-global/README.md), and $P=112-n-1$ otherwise by acyclicity. The search uses the threshold $\max(n-14,91-P)$ for $e_A$.

Two further bounds speed up the [cover and crossing searches](SHARP.md#reducing-the-number-of-covers). First $7t\le e_A+P$ by minimality. Second,

$$
8t\le E=112-c_A-c_B+t\le112-c_A+t/2,
$$

so $15t\le2(112-c_A)$. Use these bounds and $t\ge2(c_A-8)$ in addition to the original tests. The first search transfers a whole $A$ to the crossing search if a cover survives or the search passes 50,000 nodes.

## Replay

Run from this directory after the [seven-cube verification](../dec12-global/README.md#replay).

~~~sh
g++ -O3 -std=c++20 -march=native eight.cpp -o eight
./eight
~~~

The program uses the [indexed generator](../dec12-global/rich.hpp) on all 2,161 marked six-faces of order at least 29. These counts include repeated images from different marked sections. No cases reached the final deletion test.

| Larger size | Masks | After initial tests | Cover nodes | Crossing searches | Crossing sets | Unresolved |
|---:|---:|---:|---:|---:|---:|---:|
|57|3,536,463|23,030|137,557,410|1,687|1,553,685,522|0|
|58|397,006|271|386,718|1|2,290,779|0|
|59|53,191|5|5|0|0|0|
|60|8,677|0|0|0|0|0|
|61|1,173|0|0|0|0|0|
|62|125|0|0|0|0|0|
|63|0|0|0|0|0|0|
|64|0|0|0|0|0|0|

The two empty rows agree with the maximum of 48 edges at those orders. They would require at least 49 and 50 edges respectively.
