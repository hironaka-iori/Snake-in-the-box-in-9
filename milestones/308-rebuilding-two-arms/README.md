# The six extremal linear forests and reconstruction of two arms

An **induced linear forest** is a collection of paths in a cube, possibly including single vertices, with no chords and no edges between different paths. Its edges equal its vertices minus its components. A single snake is the case of one component.

## Classification at half occupancy

**In every dimension $n\ge5$, exactly six isometry classes of induced linear forests occupy $2^{n-1}$ vertices.** This is the largest possible number of occupied vertices. Every class is obtained from a five-dimensional example by placing a forest in one layer and its complement in the other, repeatedly. The largest component in any such forest has just seven vertices.

The five-dimensional patterns are specified below by the vertex counts of their components. On increasing the dimension by one, each component list doubles. A complete proof reduces the statement in arbitrary dimension to six explicitly enumerated five-dimensional masks. The direct six- and seven-dimensional censuses also recover exactly the predicted patterns. [Proof, representatives and finite comparisons](theory/README.md)

| Component sizes in the five-cube | Number of labelled sets in the five-cube |
|---|---:|
| 7, 7, 1, 1 | 960 |
| 5, 5, 2, 2, 1, 1 | 480 |
| 4, 4, 4, 4 | 240 |
| Four paths of size 3 and four singletons | 80 |
| Eight paths of size 2 | 10 |
| Sixteen singletons | 2 |

Consequently $Q_9$ has exactly **30,548 labelled forests on 256 vertices**. Their possible numbers of components are 64, 96, 128 and 256. The sharp maximum at this occupancy is **192 edges in 64 components**. For comparison, Orland and collaborators construct a 208-edge forest at lower occupancy using 16 components. [Snakepit benchmark and product construction](https://arxiv.org/html/2607.15270v3#S7)

## Unique completion one vertex below half

**In every dimension $n\ge6$, every induced linear forest on $2^{n-1}-1$ vertices admits exactly one additional vertex that preserves the linear forest and fills half the cube.** Its coordinates can be read directly. In each coordinate, take the value of the unique facet containing one fewer than half its vertices. The proof shows that placing a vertex at this address introduces neither branching nor a cycle. Dimension six was checked by enumeration. A written argument covers all dimensions from seven onwards. In dimension five precisely 24,480 of the 52,832 forests on 15 vertices have no completion. [Proof and exact component counts](defect/README.md)

For the nine-cube this classifies all **7,820,288 labelled forests on 255 vertices**. Let $L(9,k)$ be the maximum possible edge count with exactly $k$ components, allowing arbitrary occupancy. The two classifications and explicit vertex deletions give

| Components $k$ | 62 | 63 | 64 | 65 | 66 |
|---|---:|---:|---:|---:|---:|
| Exact $L(9,k)$ | 192 | 192 | 192 | 190 | 188 |

There are eighteen exact values in total. Each comes with an explicit forest whose components are listed in vertex order. [All eighteen constructions](defect/q9-constructions.json)

## What a single longer snake must change

- **Every 150-edge interval** of a hypothetical 192-edge snake differs from every 150-edge interval of all 131 archived 191-edge snakes on every choice of five retained coordinates. Reversal, cube symmetries, arbitrary redrawing of the remaining four coordinates and unrestricted growth at both ends are covered. All 693,252 choices were accounted for. The exact maximum within this family is 191. [Covering argument and complete residual search](arms/README.md)
- **After deleting any one transition**, the other 191 transitions differ from every archived 191-edge donor in at least four positions, allowing any coordinate relabelling and either orientation. This includes changes at arbitrary positions on either arm. [Last-substitution lemma and complete enumeration](edits/README.md)
- At every split of 192, a join of two independently rebuilt terminal donor arms fails when each arm may translate one block or interchange two coordinate axes on a suffix. The donors are the 131 records and the two 167-edge projection escapes. All relative cube symmetries were allowed. Eight finite enumerations covered 97,268,261,750 ordered pairs of shorter arm shapes, with both ends then free to regrow. In eight dimensions, independently changing an 18-edge and a 79-edge segment from two 96-edge donors and adding one outer edge reconstructs a 98-edge snake. Both segments require an actual change. [Proof and constructions](splice/README.md)

The 131 archived 191-edge snakes all contain saturated five-dimensional faces. The commonest five-cube type among all labelled extremal forests, with component sizes $7,7,1,1$, occurs in none of those records. Carlson's 98-edge eight-dimensional snake has exactly one saturated five-face, consisting of eight parallel edges. These are observations on the specified paths. [Per-witness population and component data](theory/profiles/TABLES.md)

**A verified 165-edge snake in $Q_9$ contains the missing type.** Its first 26 edges already visit all sixteen required vertices. No archived 191-edge path can contain even this prefix as a vertex subset under cube symmetry, since a five-face cannot contain a seventeenth vertex of an induced snake. The shortest possible segment containing this face type has exactly 25 edges, attained already in $Q_8$. More generally, an exact formula gives the shortest path visiting any prescribed induced linear forest in a coordinate face when enough exterior coordinates are available. [The 165-edge vertex sequence](theory/profiles/missing/snake-165.json) · [Shortest-route theorem and 25-edge construction](face-route/README.md)

The verified single-path lower bound is 191. The contributor's upper bound is 230, with an independent full rebuild of the dependency chain still pending. [Explicit 191-edge witness and upper-bound audit](../../README.md)
