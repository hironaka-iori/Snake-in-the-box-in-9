# Realising the graph of a projected walk in a small cube

**Induced subdivision theorem.** Let a finite simple graph have $N\ge2$ vertices, $M\ge1$ edges and maximum degree $\Delta$. Put $a=\lceil\log_2 N\rceil$ and $b=\max(1,\lceil\log_2 M\rceil)$. A cube of dimension at most

$$
2a+4b+2\Delta-1
$$

contains an induced subdivision of the graph. Each edge is replaced by a path of at most $2+4b+2a$ edges. The construction takes polynomial time given the edge list. In particular, for bounded degree the entire host cube has polynomially many vertices.

**Construction.** Greedily colour the edges so that edges meeting at a vertex have different colours. At most $2\Delta-2$ colours are forbidden when an edge is assigned, so $2\Delta-1$ colours suffice. Give each vertex its own $a$-bit index, repeating each bit twice to form its address $A_u$. Distinct vertex addresses have distance at least two. Give each edge its own $b$-bit index, replacing each zero by $1100$ and each one by $0011$ to form $E_e$. Each edge address has weight $2b$. Given distinct edges $e,f$, at least two one-bits of $E_e$ lie outside the support of $E_f$.

Use separate registers for the vertex address, the edge address and a one-hot edge colour. Embed a vertex $u$ at $(A_u,0,0)$. To route an edge $e=uv$ of colour $c$, turn on colour bit $c$ at $u$, set the bits of $E_e$ one at a time, change $A_u$ to $A_v$ along a shortest path, erase the bits of $E_e$ one at a time and turn off $c$ at $v$.

**Proof that there are no unintended edges.** Routes with different active colours differ in two colour bits. Routes of the same colour have disjoint pairs of endpoints. While two such routes are setting or erasing address bits, their vertex registers differ in at least two places. When at least one is changing its vertex address, its full edge address differs in at least two places from every subset of the other edge address. Thus the interiors of distinct routes are disjoint and nonadjacent. An embedded original vertex can see a route interior only at the one step next to its own address with the edge register empty.

On a single route, each of the portions from a port through the central address change, or from that change to the other port, is geodesic while the colour bit is fixed. The two portions with different endpoint registers are separated by at least two vertex bits. These facts account for all pairs of nonconsecutive interior sites. Deactivating the colour at the two endpoints creates only their intended adjacencies. The paths therefore induce exactly a subdivision of the original graph. Isolated vertices are included by the same vertex addresses.

**Consequence for hidden coordinates.** The marker graph in the graph-colouring construction has maximum degree at most four. A shared edge marker occurs on just two vertex paths and has at most two neighbours from each. Every other marker lies on one path or connector. Replace its edges by the routes above, keeping the prescribed pauses at their original markers. Interior route vertices are visited just once. A hidden label is constant along every visible edge. A shared marker still forces the two incident vertex paths to have distinct labels of the same parity. Any other close encounter is either an intended adjacency or an incidence with this same shared marker, already protected by the distinct labels. The attainable hidden dimensions are thus unchanged. The resulting instances of the lifting problem have logarithmic visible dimension in the size of the marker graph, so the hardness statement continues to apply if the input explicitly includes the entire visible cube.
