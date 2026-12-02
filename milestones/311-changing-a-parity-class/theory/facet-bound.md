# A facet bound for snakes of arbitrary length

**Theorem.** Let \(n\ge8\), let \(P\) be an induced path in \(Q_{n+1}\), and let \(F\) be any coordinate facet isomorphic to \(Q_n\). Then

$$
|P\cap F|\le 2^{n-1}-1-\frac{(n-6)(n-3)}2.
$$

In particular the maximum permitted by this theorem is 122 vertices in a \(Q_8\) facet of \(Q_9\), 246 in a \(Q_9\) facet of \(Q_{10}\), and 497 in a \(Q_{10}\) facet of \(Q_{11}\). The length and endpoints of the path are free. The separate 192-edge result in \(Q_9\) gives the stronger upper bound 121 for that length. Attainment of the arbitrary-length facet bounds is open. [Length-192 facet restriction](../../310-recombining-missing-face-snakes/theory/snake-facets.md)

## Selecting a nearby forest

Set \(r=(n-6)(n-3)/2\). If a path violates the assertion, take its prefix ending at its \((2^{n-1}-r)\)-th visit to the facet, counting individual vertices. Write \(S\) for the restriction of this prefix to \(F\). Its deficiency from half occupancy is exactly \(r\). The components of \(S\) are successive runs of the path in \(F\). At most two components have order one or two. A singleton interior run would return across the same edge, and a two-vertex interior run would have a square chord.

Apply the stability theorem with \(s=n-6\). Its threshold is \(R_s(n)=s(n-5)-\binom{s}{2}=r\). There is a saturated induced linear forest \(U\subseteq F\) such that \(S\) contains \(b\le n-7\) vertices outside \(U\), and \(D=r+b\) old vertices of \(U\) were deleted. [Stability theorem and proof](../../309-rebuilding-the-missing-face/theory/outliers.md)

Of the six saturated types, all except the union of four-vertex paths have at least \(2^{n-4}\) components of order one or two. An old short component unaffected by the deletions and having no edge to an added vertex persists. At most \(D+2b=r+3b\) such components can therefore cease to be short. For \(n\ge8\), \(2^{n-4}>r+3b+2\). Indeed \(2r+6b+5\le n^2-3n-19\), which is 21 and 35 at \(n=8,9\); for \(n\ge10\) it is at most \(2^{n-4}\), as shown below. Thus the only remaining possibility for \(U\) is the four-vertex path type. [Six types and component orders](../../308-rebuilding-two-arms/theory/README.md)

## The four-vertex paths in coordinates

Write \(F=Q_3\times Q_{n-3}\), with \(y\in Q_{n-3}\) indexing the three-dimensional cells. Up to a cube isometry, on even \(y\) the four vertices of \(U\) are the geodesic

$$
000,\ 001,\ 011,\ 111,
$$

and on odd \(y\) they are its complementary geodesic

$$
010,\ 110,\ 100,\ 101 .
$$

These two paths partition \(Q_3\), their endpoint pairs are antipodal, and there are no edges of \(U\) between cells. Call a cube edge changing one of the \(n-3\) cell coordinates a crossing. The edge normal to \(F\) is excluded from this definition. Each cell can disappear from \(S\) only after deletion of its four original vertices, so \(P\) visits at least \(2^{n-3}-\lfloor D/4\rfloor\) cells. Connectedness requires at least

$$
2^{n-3}-\lfloor D/4\rfloor-1
$$

crossings along the path.

Call \(F\) the lower facet and identify the opposite, upper facet with its copy. The two original endpoints in cell \(y\) form \(E_y\). Let \(M\) be the set of upper copies of original endpoints that the path does not occupy, and put \(m=|M|\). Let \(D_e\) be the number of deleted original endpoints in the lower facet. A retained old endpoint has lower degree at most one unless it gained an edge to an outsider. Outside the two terminal vertices of the complete path, a lower vertex of degree at most one must use its upper copy. At most \(2b\) incidences enter the added lower vertices. Consequently

$$
m\le D_e+2b+2\le r+3b+2 .
$$

Let \(T\) be the occupied upper sites whose active three coordinates specify an endpoint of the *complementary* geodesic in that cell. A site of \(T\) has \(n-3\) possible neighbours among original endpoint copies in neighbouring cells, and one more among \(E_y\) in its own cell. Indeed any vertex other than an antipodal pair in \(Q_3\) is adjacent to exactly one member of that pair. As an occupied path vertex it has at most two occupied neighbours. At least \(n-4\) of these \(n-2\) endpoint copies therefore belong to \(M\).

## Bounding the number of complementary endpoints

We show that \(|T|\le m\). Otherwise, take \(m+1\) vertices of \(T\) and include all of \(M\). These sets are disjoint. Their \(2m+1\) upper sites induce at least \((n-4)(m+1)\) edges. For \(n=8,9\) we have \(m\le10,17\), respectively. The maximum number \(e(2m+1)\) of cube edges on the indicated number of vertices is given below. For the first row of dimensions use \(0\le m\le10\), and for the second use \(0\le m\le17\).

| \(m\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(e(2m+1)\) | 0 | 2 | 5 | 9 | 13 | 17 | 22 | 28 | 33 | 37 | 42 | 48 | 54 | 60 | 67 | 75 | 81 | 85 |

The maximum is given by the initial segment of the binary order, hence \(e(k)=\sum_{i=0}^{k-1}\operatorname{wt}(i)\), where \(\operatorname{wt}\) counts binary ones. The minimum positive gaps \((n-4)(m+1)-e(2m+1)\) are two in the eight-dimensional calculation and four in the nine-dimensional calculation. The table also follows as an upper bound by splitting any cube into two facets of cardinalities \(a,b\) and bounding the crossing edges by \(\min(a,b)\). [S. Hart, *A Note on the Edges of the n-Cube*, Discrete Mathematics 14 (1976), 157–163](https://www.ma.huji.ac.il/~hart/papers/n-cube.pdf)

For \(n\ge10\), \(2m+1\le n^2-3n-19\le2^{n-4}\). The last inequality holds at ten and the positive polynomial increases by less than a factor of two at every step thereafter. On \(k\) cube vertices there are at most \(k\log_2(k)/2\) edges. To see this directly, split into layers of orders \(a,b\), use the inductive bound in each layer and add at most \(\min(a,b)\) crossing edges. The required inequality is that the binary entropy at \(p=\min(a,b)/(a+b)\) is at least \(2p\); this follows by concavity between 0 and \(1/2\). For \(k=2m+1\), the edge count is therefore at most \((2m+1)(n-4)/2<(m+1)(n-4)\), a contradiction.

## Counting all crossings

In the lower facet there are at most \(2b\) crossings because \(U\) has none and every crossing must use an added vertex.

For an upper crossing, its two cells use complementary lower paths. At exactly one end of the crossing the three active coordinates are in the original lower path. If this end is an original endpoint, the other end belongs to \(T\). At most \(2|T|\) crossings can be of this kind.

If the lower site at this end is instead an original internal vertex, its upper copy is forbidden while both its lower neighbours remain present. A deleted internal site itself permits at most two upper crossings. A retained internal site above which a crossing occurs has a missing original lower neighbour and uses the vertical edge, leaving room for at most one crossing. In a four-vertex path each vertex has exactly one internal neighbour. The number of retained internal sites with a missing original neighbour is therefore at most \(D\). Thus all crossings of this second kind number at most \(2(D-D_e)+D=3D-2D_e\).

Combining both facets and the bound on \(M\), the entire path has at most

$$
2b+2|T|+3D-2D_e\le3r+9b+4
$$

crossings. In dimensions eight and nine the required minima from the cell count are respectively 30 and 61, whereas the upper bounds are 28 and 49. For every \(n\ge8\),

$$
3r+9b+5+\lfloor(r+b)/4\rfloor
\le \frac{13n^2-43n-244}{8}<2^{n-3}.
$$

At \(n=8\) the middle expression is \(30.5\). The polynomial in its numerator increases by less than a factor of two for all \(n\ge8\), since twice its value at \(n\) minus its value at \(n+1\) is \(13n^2-69n-214>0\). Hence the upper bound on crossings is strictly smaller than the number required by connectedness. This proves the theorem.

## Smaller facets

In \(Q_8\), every snake of arbitrary length occupies at most 61 sites of any \(Q_7\) facet. Otherwise take a prefix occupying exactly 62. The deficiency is two and the completion theorem gives \(b=0\), \(D=2\). All types other than the four-vertex paths still have more than two short components. Here \(m\le4\) and \(e(2m+1)<3(m+1)\) by the displayed edge table, so \(|T|\le m\). At most \(3\cdot2+4=10\) crossings are available, whereas all sixteen cells are represented and at least fifteen crossings are needed.

In \(Q_7\), a snake cannot have 32 sites in a \(Q_6\) facet. At exact half occupancy every type except the four-vertex paths has at least four short components. For the remaining type \(b=D=0\), so \(m\le2\), and \(e(2m+1)<2(m+1)\) throughout that range. Hence there are at most four crossings and at least seven are required. These lower-dimensional bounds have no asserted sharpness.
