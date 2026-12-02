# Reconstructing a whole snake from part of one parity class

Fix a set $A$ of cube vertices of the same parity. An unknown snake must visit every vertex of $A$. Its length, its endpoints, the order of those visits, the rest of that parity class and the entire opposite parity class are free.

## A necessary condition that persists when vertices are added

Let $T$ contain the prescribed vertices and any further vertices already chosen on their parity. Each opposite-parity cube vertex touching at least three members of $T$ is unavailable. If it touches exactly two, $u$ and $v$, using it in the snake would join $u$ to $v$. Two different opposite vertices joining the same pair cannot both be used, since that would make a square. If it touches only $v$, it can supply at most one incidence to $v$.

For $v\in T$, let $c_T(v)$ be the number of opposite vertices that touch only $v$ in $T$, plus the number of **distinct** other vertices in $T$ that can be joined to $v$ through an opposite vertex touching precisely that pair. The degree of $v$ in every snake containing $T$ is at most $c_T(v)$. For $v$ already in $T$, adding a vertex to $T$ can only leave $c_T(v)$ unchanged or reduce it. A former singleton label may become a pair label, a former pair label may become unusable, and two labels joining the same pair give only one possible incidence. Consequently a superset cannot occur if some $c_T(v)=0$ or more than two vertices have $c_T(v)=1$.

A prospective new vertex must be adjacent to at least one opposite vertex touching at most one member of $A$. Otherwise every opposite neighbour of that new vertex would touch at least three required vertices. This gives a finite list of possible additions. Enumerate its subsets, abandoning a branch whenever the preceding necessary condition fails. At each surviving set $T$, consider the possibility that $T$ is the whole parity class of the snake. Search for a Hamiltonian path on $T$ using the distinct pair contacts as edges. Each end can be extended by one opposite vertex touching just that end. The exact edge count is $2(|T|-1)$ plus the number of extended ends. Interleaving the actual cube labels constructs the snake. This final criterion is the [fixed-parity construction](../../300-recutting-188/free/README.md).

If $A$ already touches every vertex of the opposite parity, there is a further description. Successive visits to $A$ in any containing snake are separated by exactly two or four cube edges. In a four-edge gap the middle vertex is a new vertex on the parity of $A$, and its two neighbours each touch just their corresponding member of $A$. Indeed, an opposite vertex between two new same-parity vertices would also touch $A$ and so have degree at least three. A segment before the first or after the last visit to $A$ has at most two edges by the same argument. This statement holds in every dimension.

## The two parity classes of the marked 187-edge snakes

All 32 parity classes of the sixteen 187-edge seeds dominate the opposite parity. They give 16 distinct labelled 94-site supports. For each support the longest possible snake containing it has **exactly 187 edges**, permitting any number of added vertices of either parity. Each seed supplies the lower bound. In the complete search at most one site could be added to any of the sixteen supports before the degree condition failed. The Hamiltonian decisions for the surviving supports completed. Thus to reach 188, at least one site from each parity class of each seed must be omitted, even after any cube isometry. [All 16 unrestricted decisions](dominating-0-16.json) · [Enumeration for dominating sets](Dominating.cs)

Omitting one site can recover a 189-edge snake. In the recorded construction the omitted site is vertex 9 of the marked face. The result contains fifteen of its sixteen vertices, and its transition word is the same up to symmetry and reversal as entry 987 in the 3,754-path catalogue at length 189. With the sixteen face vertices compulsory, none of the one-omission searches reaches 188. [The 189-edge construction](all-marked-omit-1-0-16.json) · [The face-preserving calculation](all-marked-omit-1-0-16-face.json)

## Every longer snake must omit at least three vertices on each parity of every record

Let $P$ be any of the 131 archived 191-edge snakes in any isometric placement. Let $A$ be either of its 96-site parity classes. **Every snake containing any 94 sites of $A$ has at most 191 edges.** The donor itself attains equality. In particular, every prospective 192-edge snake uses at least seven vertices outside each archived donor. The result also applies to snakes of unspecified greater length, including those whose ends cannot be shortened without losing a prescribed site.

Across the 262 source occurrences there are 145 distinct labelled supports in the given coordinates. For each support, specify zero, one or two omitted sites and consider every superset of the surviving sites on that parity. In the fixed-omission searches the nominally omitted sites stay out. These three cases cover every snake retaining at least 94 original sites. Every opposite-parity site, the visiting order, and any further selected sites on the original parity are free. The enumeration works also when the base support leaves opposite vertices undominated. [Enumeration of supersets](ParityExtensions.cs) · [Fixed-omission decisions](radius.py)

| Original sites omitted | Starting cases | Hamiltonian decisions | Decision nodes |
|---:|---:|---:|---:|
| 0 | 145 | 232 distinct final supports | 530 |
| 1 | 13,920 | 2,072 | 4,454 |
| 2 | 661,200 | 14,338 | 26,762 |

The second and third rows count each decision at its own starting case. The third row exhausted 160,927,794 branches before the final Hamiltonian decisions. All three rows have zero unresolved cases. The independent verifier determines contacts from the opposite vertices, tests every possible single addition first, then combines only those additions which survived. Its Hamiltonian trees are independently replayed using the actual cube neighbourhoods. [Zero-omission certificates](certified-records-0-131.json) · [One-omission enumeration](radius-records-1-0-145.json) · [Two-omission enumeration, first twelve](radius-records-2-0-12.json) · [Remaining 133](radius-records-2-12-145.json)

For two omissions, the independent computation recovered every per-family count and replayed 12,893 distinct Hamiltonian exclusion trees in 23,583 nodes. For one omission it replayed 1,958 distinct trees in 4,046 nodes. [Two-omission independent audit](audit-records-2-0-145.json) · [One-omission independent audit](audit-records-1-0-145.json) · [Independent enumeration](AuditSupports.cs)

## Comparison with the 96-to-98 construction

For eleven 96-edge donors in the eight-cube, prescribe one parity and seek a path of at least 98 edges. Three donors (15, 16, 17) reach 98 with either parity kept entire. Donor 901 reaches 98 with its odd-indexed sites unchanged, or after removing vertex 131 from its even-indexed sites. For each parity of the other seven donors, removing up to two sites is insufficient, even when the rest of both parities can be reconstructed freely. There were no unresolved decisions. [All eight 98-edge constructions and the eleven-donor comparison](eight-through-2.json)
