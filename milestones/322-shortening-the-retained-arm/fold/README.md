# Rebuilding arms by folding two coordinate directions

Choose two directions in a cube of dimension $n+1$. Keep the other $n-1$ bits, and replace the chosen two bits by their exclusive OR. This gives a map to the $n$-cube. Name the merged direction $a$. A projected site $v$ has two possible preimages. If the omitted coordinate is written last, these are $v$ and $(v\mathbin{\oplus}e_a)+2^n$. Call the choice at position $i$ its sheet $s_i\in\{0,1\}$.

## Which walks lift to snakes?

**Theorem.** Let $v_0,\ldots,v_L$ be any walk taking a unit step at each position in the $n$-cube. It has an induced lift precisely under the following conditions.

1. Two nonconsecutive sites never differ by exactly $e_a$.
2. At a consecutive step outside direction $a$, the sheets agree.
3. Repeated sites and nonconsecutive neighbours in an ordinary direction have opposite sheets.

Conditions 2 and 3 require a consistent assignment to all positions. If the signed graph of these equalities and inequalities has $c$ connected components, including isolated vertices, there are exactly $2^c$ ordered labelled lifts whenever it is consistent. The fold applies to every induced path in the larger cube.

**Proof.** Over a single site the two sheets are opposite corners of a square. They differ in both chosen coordinates. Over neighbouring sites in direction $a$, every corner of one fibre is adjacent to each corner of the other. At an ordinary neighbouring pair the lifted distance is one for equal sheets and three for opposite sheets. Sites differing in at least two projected directions always lift to distance at least two. These distances account for every possible pair of positions. In each connected component choosing one sheet determines the rest by propagation. A consistent assignment has two choices per component. [Literal solver](folded_lift.py) · [Pairwise criterion in Lean](Fold.lean)

Contracting each maximal sequence of ordinary steps gives one variable per run. Ordinary contacts between different runs then require opposite values. A repeated site or an ordinary chord within a single run makes a lift impossible. After these contradictions and the unconditional folded-direction contacts have been removed, the remaining requirement is ordinary bipartiteness. Round 306 treats the related four-colour problem obtained by omitting three coordinates. [Earlier construction](../../306-joining-interior-segments/colour/README.md)

## Joining two eight-dimensional arms

Choose two rooted eight-dimensional donor intervals $A,B$, in either orientation. Translate each root to zero and quotient an interval by the order of first occurrence of its directions. Fix $A$ and apply every one of the $8!$ coordinate permutations to $B$. Follow $A$ backwards to its root, traverse a prescribed sequence of connector steps, and follow $B$ from the other end of that connector. A connector of length zero identifies the two roots. Every sheet choice on both arms remains free.

For a connector ending at displacement $t$, an unconditional folded-direction contact between the arms occurs when an $A$-site equals an unshifted $B$-site translated by $g=t\mathbin{\oplus}e_a$. Check this by intersecting sets of positions. With a common root the root has already been checked within each induced arm. With a single bridging edge the pair of roots is consecutive and is allowed. Longer connectors allow no such exception. Surviving words are submitted to the full sheet criterion. The probe order in the native enumeration affects only the time taken to find a forbidden contact. The ledgers count labelled placements, including symmetric orders and sheet choices only through a Boolean decision for each projected word. Each saved witness is independently lifted and all its vertex pairs are checked. [Isometry enumeration](Fold.cs) · [Donor banks and witness replay](joins.py)

## Replacing a segment inside a folded donor

For an archived path choose a coordinate pair and a cut $i$. Remove $k$ projected steps after $i$, insert a word of $d$ unit steps, and translate the whole suffix so that it meets the new connector. All $(n-1)^d$ projected words are included when the original cube has dimension $n$. Both retained arms may change sheets at every occurrence of the folded direction. This constructs paths of length $L+d-k$.

If $r\le i$ and $s\ge i+k$, the corresponding arm sites must avoid an unconditional folded-direction contact. Their displacements thus exclude all cuts in the interval from $r$ to $s-k$, with the consecutive root pair permitted for a one-edge connector. Grouping connector words by endpoint checks this restriction once per displacement and cut. Repeated ordinary steps and contacts with the connector are then removed before solving for the sheets. [Native search](Edit.cs) · [Independent path reconstruction](edits.py)

Round 307 already excludes all single insertions into the 191-edge archive when discrepancies involve at most four axes. A projected replacement of two old steps by three new steps can change more axes and lies beyond that exclusion. [Earlier four-coordinate theorem](../../307-escaping-the-projection-family/insertions/README.md)

## How many projected arms are needed?

For each endpoint $j$, keep the smallest index $s_j$ such that the interval ending at $j$ is an induced path in the projected cube. On visiting a site, discard everything through its latest nonconsecutive repeat or neighbour, preserving earlier exclusions. Thus $s_j$ is nondecreasing. In a partition of a walk into induced paths, its final piece may always be extended backwards to $s_j$. This trims or removes earlier pieces and preserves inducedness. Repeating gives a minimum partition. Two conventions are reported separately. The pieces may overlap at one joining vertex, or their disjoint vertex sequences may be joined by one edge. Minimisation considers all coordinate pairs for each donor. [Decomposition calculation](pieces.py) · [Archive sheet changes](recolouring.md)

| Least number of induced eight-cube pieces | Shared endpoint | Single bridging edge |
|---:|---:|---:|
| 2 | 25 | 25 |
| 3 | 60 | 88 |
| 4 | 42 | 14 |
| 5 | 4 | 4 |

Both columns sum to 131. Under either convention the same 25 archive records (0–24) admit two pieces, and the same four (121, 122, 125, 126) require five. [Individual folds and optimal cuts](pieces-records-0-131.json)

## An unrestricted middle between two folded arms

For a host with $L$ edges, remove the old steps between indices $i$ and $i+k$. Choose any translation of the projected suffix. All cross-arm pairs must be nonconsecutive when the new bridge has at least two edges. Reject any unavoidable folded-direction adjacency, then solve the binary sheet equations on the disjoint arms together. Fixing one component for each value of the folded bit loses no constructions. Interchanging the two original coordinate directions reverses the sheets on one bit value, and translating by the kernel of the fold reverses both. Every remaining sheet assignment is enumerated up to these isometries unless the recorded cap is reached.

Once an assignment is chosen, both arms occupy actual nine-cube vertices. Extend one tip towards the other, accepting an interior vertex when its only selected neighbour is its predecessor, with the opposite tip also required on the final interior step. This enumerates every induced bridge of the prescribed length. At selected depths a necessary condition also follows from the remaining graph. Its tip-to-tip component must have enough sites of each parity, even after repeatedly deleting leaves other than the two tips. Every simple tip-to-tip path survives these deletions. A cutoff leaves the corresponding placement open. [Nine-dimensional bridge enumeration](FreeBridge.cs) · [Literal witness and projection verification](free_bridge.py)

In all 131 archived 191-edge donors, the 43-to-44 replacement search exhausted every cut and coordinate fold. It visited 1,815,163,319 bridge-search nodes, found no length-192 path and left no placement unresolved. Consequently the discrepancy between a 192-edge target and any such folded donor cannot be covered by 43 consecutive old steps replaced by 44 new ones. If a smaller replacement worked, enlarging the interval by including unchanged steps would give a 43-to-44 replacement. This bound concerns the span between the first and last discrepancies. In particular a 192-edge target cannot start with a 148-edge terminal segment of one of these donors after folding. The two enumeration methods also gave identical lists of 222 successful placements in seven 190-edge controls. [Complete 43-step ledger](free-records-0-131-43-1-all-512-350000.json) · [32-step ledger](free-records-0-131-32-1-all-512-400000.json) · [Independent comparisons](summary.json)

The direct search through projected words has positive eight-dimensional controls. A single projected insertion recovers a 98-edge snake from four of the 25 archived 97-edge shapes. Replacing one projected step by three gives 98 from two of the eleven 96-edge donors. In the nine-cube the reference-bank arms give 200 liftable labelled placements at lengths 94 and 96 with a single bridging edge, all producing length 191. At length 192 the same bank gives no lift with a connector of zero, one, two or three steps. Every feasible split between arms of at most 98 edges is included. The arm bank consists of the Round 248 reference donors, the Round 276 high-length shapes and the two projected arms of each single-crossing record. [97-edge controls](edits-eight97-0-25-0-1.json) · [96-edge controls](edits-eight96-0-11-1-3.json) · [191-edge positive joins](joins-reference-94-1-96.json) · [Search summary](summary.json)

An independent decomposition argument gives short lower certificates for the four records requiring five pieces. Each repeated site or nonconsecutive neighbour at positions $u<v$ requires a cut in $[u,v-1]$ for disjoint pieces, or in $[u+1,v-1]$ for pieces sharing a vertex. Choose the right end of a compulsory interval with earliest right endpoint and repeat on the intervals it misses. The chosen intervals are disjoint and supply a lower bound equal to the number of cuts; the cuts themselves attain it. The 131-record census agrees under both conventions. The file retains pairs of positions for all 36 folds of each of the four hardest records. [Disjoint-interval certificates](piece-certificates.json)

## Explicit returns with 92 donor edges retained

For each oriented three-crossing geometry, fix the long and short native runs. Place a rooted terminal eight-cube arm at the far end of the short return under every coordinate permutation. Rebuild the opposite-facet path that joins the two native runs, checking all contacts with the terminal arm. The input includes the explicit 171-edge return and facet runs of four archived 190- and 191-edge snakes. At terminal length 52 this gives **two inequivalent 179-edge snakes**, retaining the first 92 edges of donor 49 and donor 59 respectively. In each construction the four successive facet runs have 92, 29, 3 and 52 edges. Adding the three crossings gives 179. The ordered paths were checked at every pair of vertices. Free regrowth at both ends of 208 trimmed constructions from 13 seeds gave no improvement; all 208 finished. [Two 179-edge vertex sequences](returns-return-seeds-52-191-166-30000.json) · [Tail placements and bridge reconstruction](return_arms.py) · [End-regrowth ledger](regrown-return.json)
