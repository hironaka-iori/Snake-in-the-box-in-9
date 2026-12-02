# A free middle between maximal archived terminal segments

Let $p$ and $s$ be the lengths of the longest initial and final segments of a hypothetical 192-edge nine-cube snake that occur in the 131 archived 191-edge snakes. The two occurrences may differ in donor, translation, coordinate permutation and direction. Rounds 301 and 304 exclude overlapping runs and gaps of zero, one or two edges. Round 303 bounds either terminal run by 149 edges. Write $w=192-p-s$.

For a gap of $w$ edges, take $b$ as the length of the shorter retained arm. Since the longer arm has length $192-w-b$, the required integer range is

$$
\max(1,192-w-149)\ \leq b\ \leq \left\lfloor\frac{192-w}{2}\right\rfloor.
$$

Both remaining pieces are nonempty because every one-edge path occurs in a donor. Interchanging the ends accounts for the opposite order. Root each retained piece at the bridge. Translation fixes this root at zero. Renaming coordinates by order of first use identifies exactly the equivalent rooted segments.

## Every bridge placement

Grow the free bridge from the root of the longer arm one legal edge at a time. A new vertex must avoid the old donor vertices and the neighbours of every non-root donor vertex. It must also avoid a repeated or adjacent earlier bridge vertex, except its immediate predecessor. At the other bridge endpoint, try every relative coordinate permutation of the rooted shorter arm. Counts by Hamming weight and coordinate half give necessary bounds. Every remaining placement is checked for all cross-arm vertex equalities and adjacencies. Longer-arm shapes are counted once per permissible direction up to coordinate renaming. This procedure also tries bridges that begin or end with extra archived edges. [Enumerator](census.py) · [Coordinate placements](../../301-arbitrary-cut-arms/Replay.cs) · [Bridge growth](../../304-missing-windows/three/Bridge.cs)

The three-edge census covers all 55 splits from 40 through 94. It produces 1,891,749 extended longer-arm shapes and 6,793,207,196 arm pairs. Of these, 617,578,263 satisfy the radial bounds and 6,314,902 the coordinate bounds. The placement recursion visited 30,929,172 partial coordinate maps and found no induced 192-edge path. Thus $p+s\leq188$. [Three-edge census with a separate line per cut](width-3.json)

With four free edges, all 56 splits from 39 through 94 were exhausted. The 4,982,199 extended longer arms give 18,339,138,436 pairs. There are 1,557,282,431 radial survivors and 15,461,200 coordinate survivors. All 75,802,476 partial maps fail to give a placement. Combining the previous widths, **$p+s\leq187$**, so at least five consecutive edges remain between the longest inherited terminal runs. [Four-edge census](width-4.json)

## Exactly maximal terminal runs

For a prospective shortest gap $w$, extending either chosen arm by its adjacent bridge edge must produce a segment absent from every donor. Otherwise an initial or final match has one more edge. To recognise this condition, store all possible immediately preceding axes for each rooted arm word at every donor position, in each direction. If the preceding axis never occurs within the arm, all unused labels are equivalent under a cube isometry fixing the arm.

During growth from the long arm, remove any first bridge step in this table. For the moving short arm, remove coordinate images that place an archived preceding step on the adjacent bridge edge. When that edge uses a coordinate absent from the moving arm, the rule for an unused label is applied when the map is complete. These restrictions enumerate precisely the case where the retained arms cannot be extended by even one matching step. To deduce $p+s\leq191-w$ from an exclusion here, all smaller exact gaps must already be excluded.

The indexed search stores a bit for every shorter arm. At each Hamming distance from the root, it intersects the masks for shorter-arm demand at most the available capacity in the longer arm and shorter-arm capacity at least the longer arm's demand. A bit survives precisely when both radial conditions hold at every distance. The scalar radial condition is also evaluated on every surviving pair, and the two totals must agree. Each survivor then receives the full coordinate-permutation search. [Exact gap implementation](tight.py) · [Radial index and maximal-end restrictions](Tight.cs)

## Using the 190-edge donors

The midpoint construction joins two 96-edge segments taken from arbitrary positions among all 1,173 donors, independently orienting each segment at their common endpoint. Reversing the completed path interchanges the segments. For $S$ rooted shapes it therefore suffices to try the $S(S+1)/2$ unordered pairs, including pairs of identical shapes. The smaller shape index determines its output block. Each completed block records the number of pairs, the radial and coordinate survivors, and all admissible placements reached before the first 192-edge witness. [Midpoint construction](whole.py) · [Block enumeration](Whole.cs)

All 46 blocks were exhausted. The 36,780 rooted 96-edge shapes gave 676,402,590 unordered pairs. Of these, 126,175,313 met the radial conditions and 24,578 met the coordinate conditions. The recursion examined 236,746 partial maps and found zero admissible placements. Hence **at least one 96-edge half of every prospective 192-edge snake is absent from all 1,173 donors**, even up to cube symmetry and reversal. [Complete midpoint census](whole-96-800.json)

The calibration takes a known 191-edge target and a shorter donor. It normalises the transition word starting at every directed position of the donor and lexicographically sorts those words. The common prefix of greatest length with a query word is attained at one of the two neighbours of its insertion point. Applying this to both ends of the target yields its exact longest initial and final matches. The saved coordinate maps give the two donor placements. A separate reconstruction uses a selected positive gap to grow the entire bridge without using the known target, compares the indexed radial count with a scalar count over every pair, and checks whether the target was recovered. [Terminal-match calculation](calibrate.py) · [Positive-case reconstruction](positive.py)

Among the 1,042 archived 190-edge donors, 691 contain at least one 14-edge segment absent from every archived 191-edge donor. Using those 691, the two inherited terminal segments cover the entire known target for 95 of the 131 records. Requiring the same shorter donor for both segments reduces this to 45 of the 131. Target 67 has the largest gap in this calculation. Its longest inherited initial segment has 14 edges and its longest final segment has 11, leaving 166 edges uncovered. For target 29 relative to donor 716, the respective lengths are 178 and 8, leaving exactly five edges. [All terminal lengths and coordinate placements](shorter-donor-ends.json) · [Explicit examples](positive-controls.json)

For that five-edge gap the enumerator considered 560 pairs at the stated cut. Both the indexed and scalar radial conditions admitted exactly 12. Exactly one placement produced a 191-edge snake, which the direct vertex check and canonical transition word identified as target 29. [Reconstruction with the 192 target vertices](positive-5.json)
