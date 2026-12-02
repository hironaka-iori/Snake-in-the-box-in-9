# Unique completion one vertex below maximum occupancy

**Theorem.** For every $n\ge6$, an induced linear forest on $2^{n-1}-1$ vertices of $Q_n$ is obtained by deleting one vertex from a unique induced linear forest on $2^{n-1}$ vertices. The dimension threshold is sharp. In $Q_9$ this describes exactly $30{,}548\cdot256=7{,}820{,}288$ labelled forests on 255 vertices. A linear forest may include isolated vertices.

### Locating the only possible vertex

Write $S$ for the given set. A four-dimensional coordinate face contains at most eight vertices of an induced linear forest. Partitioning a higher-dimensional face into four-faces gives the half-occupancy bound in every dimension at least four. For each coordinate exactly one of its two facets falls one vertex short of half occupancy. Let $z_j$ specify which facet it is. This determines a vertex $z$. Adding any other vertex would leave at least one deficient facet and overfill the opposite facet.

Every four-face disjoint from $z$ lies in a full facet and therefore contains exactly eight selected vertices. In each partition into parallel four-faces, the face containing $z$ contains seven. Give $z$ one additional unit of mass, initially allowing it to be already selected. With $m=1_S+1_{\{z\}}$, put

$$
H(x)=(-1)^{|x|}(2m(x)-1).
$$

Here $|x|$ is Hamming weight. The alternating sum of $H$ on every four-face is zero, since the sum of $2m-1$ on that face is zero. Thus its multilinear polynomial on the binary cube has degree at most three. The polynomial $H^2-1$, after multilinear reduction, has degree at most six and vanishes everywhere except possibly at $z$. A nonzero multiple of the indicator of a single point has degree $n$. Since $n\ge7$, $H^2-1$ vanishes identically. In particular $z$ was absent, and $U=S\cup\{z\}$ is a set.

### Why adding the vertex preserves the path components

It remains to show that the induced graph on $U$ is a linear forest. On each full facet disjoint from $z$, the function $H$ depends on at most four coordinate variables by the [classification at half occupancy](../theory/README.md). A variable is called essential if changing its bit can change the value of the function.

Suppose $H$ depends on all $n$ variables. Use variables $t_j=1_{\{x_j=z_j\}}$. On the facet $t_j=0$, at least $n-5$ of the other variables cease to be essential. Whenever $i$ ceases to be essential there, its nonzero polynomial derivative in $t_i$ is divisible by $t_j$. This derivative has degree at most two. For each $i$, at most two distinct $j$ can have this property. Counting ordered pairs gives $n(n-5)\le2n$, impossible for $n\ge8$. For $n=7$ equality forces every derivative to be a constant multiple of the product of two other variables. Each variable would belong to exactly one cubic monomial, so those triples would partition seven variables. This too is impossible.

Choose an inessential coordinate of $H$. On its facet disjoint from $z$, the selected vertices form a saturated linear forest. Their complement is also a linear forest. Indeed, the six-class theorem gives a direction in that facet along which selection alternates, and translating along that direction takes the forest to its complement. On the other facet, independence of $H$ in the chosen coordinate and reversal of parity put exactly that complementary selection in the same positions. No edge in the chosen direction joins two selected vertices. This proves existence, and the deficient facets proved uniqueness.

### The threshold dimensions

In dimension six the two facets along a fixed axis have 16 and 15 selected vertices. Each of the six possible full-facet types was paired with every one of the 52,832 labelled 15-vertex five-dimensional forests. Shared vertices give the crossing edges. The calculation discarded a pair if a crossing produces degree three or if the combined graph contains a cycle. Multiplication by the orbit size and by the two facet orders gives exactly 142,528 labelled forests. All are single deletions from the 4,454 saturated masks. In dimension five only 28,352 of the 52,832 forests on 15 vertices extend; the other 24,480 give counterexamples. The explicit example in the record was checked against every possible additional vertex. [Census, explicit counterexample and counts](exceptional.json)

For a concrete five-dimensional obstruction, take vertices $0,2,4,5,7,9,10,17,19,22,24,26,28,29,31$, written as binary integers. The deficient facets force the candidate 15. Adding it closes the cycle $15,7,5,4,0,2,10,26,24,28,29,31,15$.

### Exact consequences in nine dimensions

The 256-vertex forests have 64, 96, 128 or 256 components. Removing an isolated vertex decreases the component count by one, removing a non-isolated endpoint preserves it, and removing an internal vertex increases it by one. Reading the six component lists, the complete set of counts at 255 vertices is

$$
\{63,64,65,95,96,97,127,128,129,255\}.
$$

Let $L(n,k)$ denote the maximum edge count over induced linear forests with exactly $k$ components. Since edges equal vertices minus components, the classification gives the following exact values. Each row is also constructive. To move down one or two component counts from its centre, delete that many isolated vertices of the corresponding saturated type. To move up, delete an internal vertex in each of that many different nontrivial path components. For the final row take the requested number of vertices of a parity class.

| Component counts $k$, in order | Corresponding values of $L(9,k)$ |
|---|---|
| 62, 63, 64, 65, 66 | 192, 192, 192, 190, 188 |
| 94, 95, 96, 97, 98 | 160, 160, 160, 158, 156 |
| 126, 127, 128, 129, 130 | 128, 128, 128, 126, 124 |
| 254, 255, 256 | 0, 0, 0 |

The upper bounds use the occupied vertex counts 256, 255 and at most 254. The single-component value $L(9,1)$ remains open. [All eighteen extremal forests as ordered paths](q9-constructions.json) · [Construction and verification](constructions.py) · [Finite census below dimension seven](exceptional.py) · [Original definition of the benchmark](https://arxiv.org/html/2607.15270v3#S3)
