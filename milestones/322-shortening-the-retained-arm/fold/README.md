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
