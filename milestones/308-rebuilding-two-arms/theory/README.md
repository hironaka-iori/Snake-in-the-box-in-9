# Saturated coordinate faces and relative placements

## The six largest induced linear forests of the five-cube

Every five-dimensional face is a union of two adjacent four-dimensional faces. Each four-dimensional face meets a snake in an induced linear forest of at most eight vertices. Hence a five-dimensional face contains at most sixteen, and equality requires eight vertices in every four-dimensional facet in each of the five directions.

There are exactly six isometry classes of induced linear forests attaining sixteen vertices in \(Q_5\). Each row gives the number of labelled vertex sets in that class, the number of connected components, and the numbers of edges in its five directions, up to reordering. All direction counts and component counts are even. Every such forest has a coordinate on which no edge runs.

| Labelled sets | Components | Edges by direction |
|---:|---:|---|
| 960 | 4 | 0, 2, 2, 4, 4 |
| 480 | 6 | 0, 0, 2, 2, 6 |
| 240 | 4 | 0, 0, 4, 4, 4 |
| 80 | 8 | 0, 0, 0, 4, 4 |
| 10 | 8 | 0, 0, 0, 0, 8 |
| 2 | 16 | 0, 0, 0, 0, 0 |

For the complete enumeration, split the five-cube along a fixed coordinate. Each half must be one of the 14,911 induced linear forests in \(Q_4\). The first half has 102 orbits under its 384 cube isometries. Fix a representative \(A\), enumerate every admissible second half \(B\), and multiply the counts by the orbit size of \(A\). All edges across the split are the distinct shared four-bit labels in \(A\cap B\). Reject a crossing at a vertex already of degree two within its half. Contract the path components of both halves. The available crossing edges must form a forest in the resulting multigraph, including the exclusion of two parallel edges. If there are \(h\) crossings, the union then has \(c_A+c_B-h\) components. This enumerates exactly 64,233,113 labelled forests including the empty set. [All counts by occupancy, components and crossings](face_pairs.json) · [Enumeration](FacePairs.cs)

A second enumeration independently selects the two halves with seven or eight vertices, uses no orbit reductions, and examines the actual five-dimensional graph of every pair with total occupancy at least fifteen. It checks each selected vertex's degree and finds the connected components directly. Exactly 52,832 labelled forests have fifteen vertices and 1,772 have sixteen. Orbits of the latter under a single translation and the four adjacent coordinate transpositions give the six rows above. The counts agree with the first enumeration in every dense case. [Representatives, counts and direct verification](direct_faces.json) · [Direct graph enumeration](DirectFaces.cs) · [Orbit construction](direct_faces.py) · [Execution receipts](runs/)

| Number of components | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Greatest occupancy | 0 | 14 | 14 | 15 | 16 | 15 | 16 | 15 | 16 | 15 | 14 | 13 | 14 | 13 | 14 | 15 | 16 |

## Classification in every dimension

**For every \(n\ge5\), all induced linear forests of order \(2^{n-1}\) in \(Q_n\) belong to exactly six isometry classes.** Each is obtained by placing one of the six five-dimensional representatives in even layers of \(Q_{n-5}\) and its complement in odd layers. The complement is a translate of its representative. The number of labelled forests is

$$
2+2n+8\binom n2+72\binom n3+192\binom n4.
$$

Partitioning the cube into four-faces shows that every four-face of such a forest contains exactly eight vertices. Every five-face then contains sixteen. Let \(g(x)=(-1)^{|x|}(2\mathbf{1}_S(x)-1)\). An inessential coordinate of \(g\) exchanges membership everywhere across its edges. Conversely, an edge-free direction pairs all selected vertices with unselected ones by half occupancy. These observations apply to every five-face because fixing coordinates changes the local parity twist only by an overall sign.

A function with at least five essential variables has a restriction to five variables retaining all five. Starting with an essential one-variable restriction, consider its truth table on the free variables as the fixed setting varies. If all such tables agreed, the full function would depend only on the current variables. Take the first change along a walk of fixed settings and retain the bit on which this change occurs as one more free variable. One slice supplies the previous essential variables, and the two different slices show that the new one is essential. Iterate. This is Salomaa's restriction theorem. Since every saturated five-face has an unused direction, the global \(g\) has at most four essential variables. Choose five coordinates containing them all. Every other coordinate complements membership, forcing the product. Conversely each construction induces a forest because its adjacent layers are disjoint and each layer is a translate of the original forest. The distinct edge-direction counts distinguish the six resulting classes. [Salomaa, Theorem 1](https://www.acadsci.fi/mathematica/1964/no339pp01-11.pdf#page=3)

For a chosen set of \(d\le4\) essential variables, the allowable truth tables are independent of dimension once \(n\ge5\). The five-dimensional orbit sizes grouped by \(d\), divided by \(\binom5d\), give the coefficients \(2,2,8,72,192\). Independently joining every possible second facet with each first-facet orbit reproduces all six classes in dimensions six and seven, with 4,454 and 9,424 labelled forests, respectively. [Exact enumeration](saturated.py) · [Representatives and orbit counts](saturated.json)

For a forest with \(k\) components, the vertex count equals its edge count plus \(k\). Writing \(L(n,k)\) for the greatest edge count with \(k\) components, \(L(n,k)+k=2^{n-1}\) occurs exactly when \(k\in 2^{n-5}\{4,6,8,16\}\). The largest edge count at half occupancy is \(3\cdot2^{n-3}\); in dimension nine it is 192 edges with 64 components. Orland et al. introduced the alternating construction and proved the general half-cube bound. They also construct a 224-vertex forest with sixteen components and 208 edges in \(Q_9\). Their example illustrates the role of the vertex count in the present classification. [Product snakepits and half-cube bound](https://arxiv.org/html/2607.15270v3)

## Consequences for a snake

Project a snake onto all but four coordinates. At a visited base vertex \(x\), let \(v_x\) count occupied private corners and \(c_x\) count distinct consecutive runs there. The runs are the local path components because any edge between different runs would be a chord. Call a site saturated when \(v_x=8\).

For adjacent saturated sites \(x,y\), let \(h\) count crossings directly between them. Their union has sixteen vertices in a five-cube and \(c_x+c_y-h\) components. The six classes show that \(h\) is even, \(c_x,c_y\) have the same parity, and \(c_x+c_y-h\ge4\). If \(h>0\), at least one of the four private directions occurs in neither local forest, since the union has an unused edge direction and the separating direction is used.

The possible component counts at a saturated site are 1, 2, 3, 4 and 8, by the [four-cube catalogue](../../307-escaping-the-projection-family/fibres/spectrum.json). Suppose \(c_x=1\) at a saturated site. A saturated neighbour must have an odd component count of at least three, so \(c_y=3\) and \(h=0\). Every crossing at \(x\) therefore leads to a site with fewer than eight vertices. If two saturated sites both have two components, the same component inequality gives \(h=0\).

**A snake visiting at least two projected sites has a site below capacity.** Suppose all its sites were saturated. Every crossed base edge is used an even number of times, so its two endpoints project to the same site. The total number of runs is odd. Along the connected projected support, all \(c_x\) have common parity. Consequently they are all odd. The single-run case forbids any crossing to a saturated neighbour, so \(c_x=3\) everywhere. Every crossed base edge is used exactly twice, by the component inequality. In the simple graph of crossed base edges, each vertex has degree three except the common endpoint site, which has degree two. This bipartite graph cannot exist: the sums of its degrees on opposite parity sides would differ by a number congruent to one or two modulo three. This proves the assertion.

**If a 192-edge snake visits precisely 25 projected sites in \(Q_5\), it uses at least 36 visible transitions.** Put \(R=\sum_x c_x\) and, at occupied sites, define \(\delta_x=8-v_x\) and \(e_x=c_x-1\). Thus \(\sum\delta_x=7\) and \(\sum e_x=R-25\). Let \(I\) consist of the saturated single-run sites. It is independent. Every occupied neighbour \(y\) of \(I\) has \(\delta_y+e_y\ge2\). With \(v_y=8\), the adjacent union has at least four components and therefore \(c_y\ge3\). With \(v_y=7\), the adjacent union has fifteen vertices and at least three components, so \(c_y\ge2\). The remaining occupied sites outside \(I\) each have cost at least one. Therefore

$$
R-18\ \ge\ 25-|I|+|N(I)\cap\mathrm{occupied}|
\ \ge\ 18+|N(I)|-|I|.
$$

If \(I\) is empty then \(R-18\ge25\). For non-empty independent \(I\), regularity gives \(|N(I)|\ge |I|\). Equality means every edge at \(N(I)\) returns to \(I\), so connectedness forces \(I\) to be one entire parity side. In that case precisely sixteen runs are spent on this parity side, each at a different site. Alternating the projected sites gives \(R\le33\), contradicting \(R\ge36\). Thus \(|N(I)|\ge |I|+1\) and \(R\ge37\). Exactly \(R-1\) transitions change a visible coordinate.

Without the 25-site assumption, consecutive pairs of runs occupy a common five-cube and form one induced path there, hence contain at most 14 vertices together. A final unpaired run contains at most eight. Covering 193 vertices therefore requires at least 28 runs and 27 visible transitions. Neither restriction excludes all paths visiting 25 sites.

## Aligning connected pieces by their distances

Let a specified set of cube vertices be the union of at most three connected subgraphs. Every map on this set preserving all pairwise Hamming distances extends to a cube isometry, in any dimension. To see this, select an edge \(uv\). For any point \(p\), the sign of \(d(p,u)-d(p,v)\) determines its bit on that edge's coordinate relative to \(u\). For any other marked edge, these signs at its two endpoints differ precisely if it uses the same coordinate. Thus all coordinates used on the marked edges acquire a well-defined injective matching to coordinates in the image, with their bit complements determined. Remove these coordinates on both sides. Remaining words are constant on each connected component and their pairwise distances still agree.

At most three words remain. Translate one to zero. For two remaining words \(x,y\), the numbers of coordinates of the four types \(00,01,10,11\) are determined by the dimension, \(|x|,|y|\) and \(d(x,y)\), since the number of type \(11\) is \((|x|+|y|-d(x,y))/2\). Matching each type gives the required coordinate permutation. The product of the factorials of their multiplicities counts the extensions once the marked edges have fixed their coordinates. If there are fewer than three residual words, omit the unused rows. This describes all symmetries compatible with the labelled point correspondence. Extra inequalities excluding chords at unprescribed pairs must be imposed when only part of an arm's vertices are prescribed.

For arbitrary sets of landmarks in \(Q_9\), the sharp general local arity is four. An explicit criterion tests equality of the Hamming weights of the XOR of every pair and every quartet of corresponding vertices. After translating a reference vertex to zero, these values give every Walsh coefficient of orders one through four for the multiset of coordinate columns. Two different integer multisets whose marginals agree through order four have positive difference mass at least \(2^4\): choose a coordinate on which two support points differ, restrict to each bit value and induct on the order, with base case equal total mass. The column multisets each have size nine, so they must agree. Permutations within equal column groups then give all isometries. The general arity is an established result of Cherlin, Martin and Saracino, Theorem IV A. [Arities of permutation groups](https://sites.math.rutgers.edu/~cherlin/Paper/1996Arities.pdf#page=30)
