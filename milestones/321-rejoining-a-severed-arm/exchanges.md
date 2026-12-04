# Rejoining a path after a one-vertex exchange

Fix an induced path with vertices $p_0,\ldots,p_m$. Remove any one vertex $p_i$, insert a previously unoccupied cube vertex $x$, and allow any ordering of the new set that induces a path. The order can change along an entire arm even though the occupied set changes at only one site.

If $p_i$ was an endpoint, the remaining path has two endpoints. The new site must have exactly one neighbour among its vertices, and this neighbour must be an endpoint. If $p_i$ was internal, the remaining components are the two intervals before and after $i$. The new site must have exactly two neighbours among the surviving vertices, one endpoint in each component. These conditions are necessary because every retained edge must occur in the resulting induced path. They suffice because the components are induced, with no cube edges between them. Orient each interval towards or away from the new site as appropriate. This also covers a one-vertex component.

Before deletion, only sites with at most three neighbours in the path need consideration. A third neighbour must itself be the site removed. Every valid exchange is reversible. Together with the two endpoint operations and the transposition of two coordinates on a terminal arm from Round 319, this gives an undirected graph on path shapes. The enumeration takes the closure above a specified minimum length. [Enumeration](Exchange.cs) · [Coordinate convention and witness checks](exchange.py)

| Donors | Minimum length | Distinct reachable shapes | 189 edges | 190 edges | 191 edges |
|---|---:|---:|---:|---:|---:|
| 1,173 archived snakes of 190 or 191 edges | 190 | 1,173 | 0 | 1,042 | 131 |
| Same | 188 | 18,413 | 3,981 | 1,042 | 131 |
| Same | 187 | 62,961 | 4,091 | 1,042 | 131 |
| 11,527 archived and reconstructed donors of lengths 188 to 191 | 187 | 65,709 | 4,220 | 1,042 | 131 |

Every row reached closure. From any donor in the last row, any sequence of these four kinds of move reaching 192 edges must pass through 186 edges or fewer. The enlarged bank includes the 6,558 earlier 188-edge donors, the 3,754 reference 189s, the inverse constructions from Round 316, and the 1,173 longer paths. Equivalent initial shapes are merged. At length 189 the final row contains **466** shapes outside the 3,754-shape reference bank. This comparison includes 42 previously known inverse donors already in the starting set. All 466 vertex sequences were checked against the cube neighbour relation. [Full enumeration](extended-187-850000-harvest.json) · [All 466 canonical transition words](extended-187-850000-harvest-outside189.txt.gz)

Even the original 1,173 seeds reach 434 paths outside that reference bank. An explicit two-move construction first removes an endpoint of ledger entry 136 and then replaces the vertex at index 25 by site 64 in the canonical coordinates of the shortened path. The resulting 189-edge snake and its two predecessors passed independent pairwise distance checks. In a canonical word, each letter denotes a coordinate step. Coordinates are numbered from zero in order of first use. [Explicit chain and census](bank-187-650000-harvest.json) · [434 verified words](bank-187-650000-harvest-outside189.txt.gz)

Three separate runs reached their size limits. The 350,000-shape run from the original bank at floor 185, and the 240,000-shape runs from the smaller family at floor 184 and Carlson's eight-cube snake at floor 92, give only partial reachable sets. [Full-bank partial run](bank-185-350000.json) · [Smaller family](small-184-240000.json) · [Eight-cube run](eight-92-240000.json)
