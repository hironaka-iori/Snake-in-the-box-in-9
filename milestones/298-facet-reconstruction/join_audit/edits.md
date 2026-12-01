# Small repairs of a joined walk

Let $W$ be the set of sites of a joined walk with one or two chords. Retain all but at most two sites of $W$ and insert at most two sites outside $W$, anywhere in the nine-dimensional cube. The order of the resulting path is free. Reversing the original walk, translating it, or permuting its coordinates preserves every repair. Equality of the normalised ordered transition sequences, up to reversal, therefore suffices to search just one representative.

The search enumerates every subset of at most two deletions. Write $n,e$ for the numbers of retained sites and induced edges. Any vertex that still has more than two neighbours rules out a path. When all retained degrees are at most two, $e>n-1$ implies a cycle. If $e<n-3$, at most two insertions cannot make a connected path: each inserted site contributes at most two induced edges to a possible final path, while increasing the required edge count by one.

Every nonempty retained set in this search has at least 191 sites. For any connected final answer, the new sites can be ordered by their distance from that retained set in the final path. In this order each added vertex touches at least one already selected site. The search therefore considers all new neighbours of selected vertices of degree below two. It rejects a site with more than two contacts or with a contact of degree two. These violations persist upon adding further sites. If both inserted sites touch the retained set, the smaller label can be inserted first. If only one does, that site is inserted first regardless of its label.

A candidate with at least 193 sites and exactly $n'-1$ induced edges, where $n'$ is its final size, is checked for connectivity by walking from an endpoint. Reaching every vertex gives an induced path because all degrees are at most two. An independent all-pairs comparison then checks any reported witness, including the declared removals and additions.

For a consecutive subpath of the original walk, validity means that it contains no pair of chord endpoints. For each starting index, the earliest ending endpoint of any surviving chord gives the first invalid ending index. Every 191-edge trimmed path is compared against the ordered transition sequences of all 131 archived snakes, up to isometry and reversal.

## Results

The 731 supplied walks reduced to 650 ordered shapes. Of these, 216 had 193 sites and one chord, 418 had 193 sites and two chords, and 16 had 194 sites and two chords. There were 12,172,404 deletion sets. The degree, size and edge-count conditions left 165,327 for insertion search. The search examined 36,055 nonempty added sets. No repair reached 192 edges.

Consecutive endpoint trims gave 183 occurrences of 191-edge paths in the representative walks, including 176 trims at a single end. They represented 115 distinct shapes, all identified with archived donors by explicit cube isometries. [Complete results and original walk references](edits-results.json)
