# Joining two independently chosen facet patterns

In each facet choose any one of the 1,138 occupied patterns in the 191-edge archive. Put one pattern $A$ in the lower facet and any isometric image $g(B)$ of the other in the upper facet. All cube edges within either pattern are already determined. There is one crossing edge for each site of $C=A\cap g(B)$.

Suppose one facet contains $c$ path components, of which $s$ are singletons, and the joined snake has $h$ global endpoints in this facet. Each singleton must have its crossing present and is then a global endpoint. Each of the $2(c-s)$ other component ends either crosses or is a global endpoint. No internal vertex of a component can cross. Consequently the number of crossing edges is

$$
k=s+2(c-s)-(h-s)=2c-h.
$$

The endpoint counts on the two sides sum to two. Thus the component counts differ by at most one and $k=c_A+c_B-1$. Equal component counts require one global endpoint on each side. Otherwise the side with one extra component contains both global endpoints.

The enumerator keeps every possible crossing set for a side supplying zero or one global endpoint. For a side supplying two, it generates the crossing sets in turn. To specify a set it includes all singleton sites and all but $h-s$ degree-one sites. Two prospective crossing sets can agree under a cube isometry only if their sizes agree and the multisets of distance histograms about their own vertices agree. A digest of these data narrows the pairs to inspect. A collision only causes an extra comparison.

For a surviving pair, fix one source crossing site and consider every target crossing site with the same histogram. The remaining freedom is a permutation of the eight coordinates. For each axis, count the source crossing sites which differ from the fixed site in that axis, grouped by Hamming distance. These counts must agree on corresponding axes. Enumerate every permutation preserving them. For each permutation, the chosen anchor sites determine the unique translation. The program then checks that the crossing sets map exactly, that the two full facet patterns intersect exactly at these sites, and that the induced graph is one path. The last check counts the degrees and walks between the two endpoints, rejecting any detached cycle.

The count of placements uses the side with both endpoints as source when the endpoint counts differ. For equal counts the larger class index is the source. A pair of identical classes retains the two facet labels. Every unordered class pair and relative isometry is covered up to exchanging the two facet labels. A path attaining the threshold is stored for every successful class pair.

## The expanded catalogue

The 1,042 donors with 190 edges and the 131 donors with 191 edges give 21,114 labelled facets. The independent catalogue check verified every original path and mapped each labelled facet onto its listed representative. It compared the distance histograms of representatives and searched for an isometry whenever two signatures agreed. Exactly 8,278 inequivalent occupied facet patterns resulted. [Explicit maps and archive digests](extended-corpus-audit.json)

For joins large enough to have 192 edges, 165,490 pairs of prospective crossing sets passed the histogram and size filters. Of the 101,011,116 relative maps considered after fixing an anchor, 98,172,543 mapped the crossing sets exactly. Every one introduced at least one further vertical contact. The largest possible join in this catalogue is therefore 191 edges, attained by the archived 191-edge donors. [Independent enumeration](extended-192-0-8278.json)

At the 191-edge threshold, 587,979,019 maps preserved the required crossing sets. Exactly 2,131 introduced no extra vertical contact. Of those, 1,406 gave a single path and 725 left at least one additional component. The 1,406 placements came from 1,173 distinct unordered pairs of facet shapes. Normalising each path's ordered coordinate flips, in both directions, produced exactly 131 inequivalent snakes. These are precisely the original 131 archived 191-edge snakes. The census records a complete ordered witness, its multiplicity and an explicit cube map from the original donor for each shape. [All maximisers](extended-census-191-0-8278.json)
