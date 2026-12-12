# Snake-in-the-box in nine dimensions

A snake is a path through a hypercube in which two vertices are neighbours exactly when they are consecutive on the path. Its length counts edges. The question is how long such a path can be in the nine-dimensional cube.

**The exact maximum is open. This branch proves $191 \le a(9) \le 223$.** A least-used coordinate cuts any 224-edge snake into at most 13 paths in each eight-face. The [computer-assisted proof and replay](milestones/dec12-facets/THRESHOLD.md) show that an induced union of at most 13 paths in the eight-cube has at most 112 vertices. Eight paths suffice to attain 112. The [191-edge witness](outputs/snake9_witness.json) has 192 distinct vertices.

The [seven-cube classification](milestones/dec12-global/README.md) gives the exact maximum number of edges for every forest order from 55 through 64. The [overlap census](milestones/dec12-construction/README.md) shows that a longer snake must omit at least five vertices of each colour of every placed record in the archive.

The short explanation compares 96- and 98-edge parents. The full paper gives the construction and the proofs. [Short explanation (PDF)](paper/pdf/snake9_frontier_explanation.pdf) · [Full paper (PDF)](paper/pdf/snake9_research.pdf) · [Manuscript sources and verification](paper/README.md)

**The [sharp maximum is 189 edges across all 3,580 placements of a 34-edge longer return](milestones/dec12-returns/completion.md)** with the two marked arms and 13-edge short return fixed and both returns crossing at both tips. Placement 1687 has exact maximum 183. [Reconstruction and proof scope](milestones/339-rebuilding-at-1-and-97/README.md) · [Using both new crossings](milestones/339-rebuilding-at-1-and-97/crossings.md)

**The 168 placements with tip 69 of the 34-edge longer return give at most 191 edges with the marked arms and 13-edge short return fixed.** Both designated returns cross at both tips. Rebuilding the opposite facet gives exact maximum 184 at 1695 and 2159. [Constructions and proof scope](milestones/338-moving-the-crossing-to-69/README.md) · [New starting paths](milestones/338-moving-the-crossing-to-69/geometry/README.md)

**All 128 placements of the 34-edge longer return with tip 82 give exact maximum 189, with the opposite facet and both global ends free.** Both native returns cross at both tips. Moving the longer crossing from 82 to 88 yields two 187-edge constructions. All 128 placements with tip 82 and the fourteen with tips 26 and 88 or 88 and 122 exclude 192 with the opposite facet free. [Ordered paths, crossings and scoped bounds](milestones/337-shortening-the-longer-return/geometry/README.md)

**The maximum is 191 with the two marked native arms and both maximum nonterminal returns.** The marked native arms have lengths 12 and 35. Both prescribed returns, of lengths 13 and 35, must cross at both tips. All other native and opposite sites are free. All 1,936 candidate native occupations are covered. A 191-edge path contains 42. Without 42, all 968 occupations are bounded by 191 and a verified path reaches 189. [Occupations, witnesses and proof coverage](milestones/336-removing-the-native-extension/geometry/README.md)

**All eleven 12-edge short returns give exact maximum 188 at each of longer-return placements 378, 408, 563 and 565.** Only short return 10 attains 188 in these four placements, and its opposite site 427 is compulsory. The corresponding 13-edge short return had maximum 187. Across all 418 placements with longer tip 75 the exact maximum is 191. The opposite facet and both global ends are free. [Short-return constructions and exact bounds](milestones/335-changing-the-short-return/README.md) · [Seven- and six-cube comparisons](milestones/335-changing-the-short-return/comparison/README.md)

**The marked arms with 42 and two maximum-length nonterminal returns have exact maximum 191.** This covers all 858 longest-return placements and all 968 candidate native occupations that contain the two marked arms with 42, even with extra native sites and the opposite facet free. Shortening the short return by one edge gives 188 in two placements with sharp ceiling 187 before the change. [The containment theorem](milestones/334-rebuilding-all-long-returns/geometry/extra.md) · [Construction and exact scope](milestones/334-rebuilding-all-long-returns/README.md)

**The four longer returns that reached 185 by changing one connector each have exact maximum 187 with the entire opposite facet free.** For two of them, retaining the 26-site connector from 457 to 417 limits the snake to 185. Retaining the 20-site connector from 434 to 378 permits 187 in both. [Paths, exact occupations and proofs](milestones/333-releasing-a-second-connector/README.md) · [Lower-dimensional comparison](milestones/333-releasing-a-second-connector/comparison/README.md)

**With both native returns at maximum length, extending the marked arm through 193 gives at most 191 edges.** This covers all 24 compatible longer returns with or without site 42, with the opposite facet free. Keeping 42 alone gives an exact maximum of 187 for longer-return placement 378. Separately, 2,076 unchanged opposite sets from the 191-edge archive have joint exact maximum 191 even when both returns vary in length. [Construction, square argument and exact scope](milestones/332-escaping-the-native-exchange-component/README.md) · [Marked continuation](further-research/routes/ACTIVE.md)

Fixing the marked 12-edge and 35-edge native arms leaves two compartments with longest returns of 13 and 35 edges. The longer compartment admits 858 maximum placements. Of the 510 outside the earlier exchange component, 24 permit the second marked arm to grow at site 193. [Native placement theorem and opposite-facet reconstruction](milestones/331-rebuilding-the-longer-return/README.md)

**A 189-edge snake realises the 13-edge short return.** Its exact native occupation permits no longer completion, even with every other opposite-facet site free and both designated returns nonterminal. Adding native site 42 gives a 191-edge example with the same four marked intervals. [Ordered constructions and proofs](milestones/330-lengthening-two-returns/README.md) · [Active route](further-research/routes/ACTIVE.md)

A 192-edge snake obtained by exchanging vertices within the two returns of either studied near-record parent must omit at least seven original opposite-facet vertices. This covers all 505 native occupations from the 190-edge parent and all 1,044 from the 191-edge parent. [Exchanges and exact scope](milestones/329-moving-a-return-port/README.md) · [Round 329 handoff](milestones/329-moving-a-return-port/PAUSED.md)

**Three placed native intervals of 47, 34 and 12 edges have exact containment maximum 191.** Requiring the two outer intervals to belong to nonterminal returns lowers the exact maximum to 190. A two-deletion, three-addition construction attains 191 and recovers an archived record. [Both witnesses and exact proofs](milestones/328-rebuilding-a-near-record-double-return/README.md)

A 190-edge construction retains 47 edges of donor 59 with two nonterminal returns. Among the two 88-edge subwindows of its marked arm, one excludes all paths of at least 191 edges with two returns. The other leaves only six native occupations at 192. [Near-record starting sequence and proof](milestones/327-releasing-a-tip-for-two-returns/README.md)

**Two nonterminal returns around the first 89 edges of donor 59 give at most 190 edges.** A 177-edge construction uses two two-edge returns. Lengthening one return gives 180. [Constructions and checked exclusion](milestones/326-rebuilding-two-connectors/README.md)

**Two optimal seven-dimensional donors placed in opposite facets, with arbitrary deletions, give at most 90 edges in eight dimensions. This bound is attained.** For five successful eight-dimensional donors, two nonterminal returns are impossible with 90 consecutive donor edges but occur for nine of the 89-edge intervals. A verified 184-edge nine-cube example makes one return while retaining 92 edges. [Two-parent theorem](milestones/325-splicing-two-eight-dimensional-snakes/README.md) · [Return thresholds and 184-edge witness](milestones/323-return-at-91/README.md) · [The final 91-edge interval of donor 59](milestones/324-maximising-a-returning-arm/README.md)

**Removing one or two terminal edges from any of five specified 96-edge donors still gives an interval with exact nine-dimensional containment maximum 191.** With the full donor present, there are exactly 25 possible 191-edge snakes across the five donors. Each contains its donor at an endpoint. In any snake of at least 192 edges, a nonterminal return to the original facet permits at most 91 consecutive edges of these donors. [Round 322 proof, constructions and checked refutations](milestones/322-shortening-the-retained-arm/README.md)

**The longest nine-dimensional snake containing any one of five specified 96-edge eight-dimensional snakes has exactly 191 edges. A snake containing Carlson's entire 98-edge example has at most 187 edges, or 186 if the interval is strictly internal.** Both ends and all coordinate directions are free in these comparisons. [Proof and checked certificates](milestones/321-rejoining-a-severed-arm/README.md) · [Eight-dimensional comparison](milestones/320-arm-escape-depth/pivot.md)

Every one of the 131 archived 191-edge snakes can be constructed from a shorter snake by moving one interval and rebuilding both connections. In each case both connections can be longer than shortest paths. Any new 192-edge construction must visit at least seven of the eight bit patterns on every triple of coordinates and at least thirteen of sixteen on every quadruple. All 131 records visit all sixteen patterns on every quadruple. [Round 313 constructions, coverage theorem and search](milestones/313-three-coordinate-intervals/README.md)

Starting with all 1,173 archived 190- and 191-edge snakes, repeated endpoint moves and suffix rotations interchanging two coordinates reach exactly 801,464 shapes while the length stays at least 180. Reaching 192 by these moves requires an intermediate path of at most 179 edges. [Round 320 proof, scope and enumeration](milestones/320-arm-escape-depth/README.md)

## How many vertices of a 191-edge snake must change?

Every snake longer than 191 edges must omit at least four of the 96 vertices on each parity of every archived 191-edge donor, in every placement. A 192-edge candidate therefore needs at least nine vertices outside each donor. Among eleven shorter donors in the eight-cube, four can retain one parity intact in Carlson's 98-edge snake. The other seven lose at least eleven sites even on their better-preserved parity. [Round 311 proof and constructions](milestones/311-changing-a-parity-class/README.md)

The 131 recorded 191-edge shapes split into two groups of sizes 127 and four. Even in the closest placement, paths from different groups share at most 130 of their 192 vertices. Every snake in the nine-cube occupies at most 121 sites in any coordinate facet, independently of its length. [Exact separation of the groups](milestones/311-changing-a-parity-class/parity/separation/README.md) · [Facet occupancy proof](milestones/311-changing-a-parity-class/theory/arbitrary122.md)

Lifting an interval and repairing its joining vertices recovers an optimal eight-dimensional snake of 98 edges from donors of both 94 and 96 edges. The corresponding nine-dimensional searches exhaust the specified 188- and 190-edge catalogues without a 192-edge construction. For each of the six closest pairs of 191-edge records, any longer snake that keeps all 130 common sites must use at least three sites outside their union. [Round 312 constructions, exclusions and resumption point](milestones/312-lifting-a-donor-interval/README.md)

## How long can a snake with the missing five-face be?

A verified 187-edge snake contains two seven-vertex paths and two isolated vertices in one five-dimensional face. None of the 4,927 archived paths of lengths 189 through 191 contains this face in any position. Every snake with this face and at least 179 edges can share at most 142 consecutive edges with any archived 191-edge path. A separate theorem classifies all induced linear forests on 247 through 256 vertices in the nine-cube and bounds the population of every eight-dimensional facet of a prospective 192-edge snake between 71 and 122. [Round 309 results](milestones/309-rebuilding-the-missing-face/README.md) · [187-edge witness](milestones/309-rebuilding-the-missing-face/transplant/snake-187.json)

## What can occupy half of a hypercube?

In every dimension $n\ge5$ there are exactly **six shapes**, up to cube symmetry, of induced linear forests occupying half the vertices. In the nine-cube the sharp maximum at 256 vertices is 192 edges in 64 components. Every induced linear forest on 255 vertices extends to a unique one on 256. This gives exact optima for specified component counts and a separate restriction on single paths: a 192-edge snake cannot share any 150-edge interval with any of the 131 archived 191-edge snakes after projection onto five coordinates. [Round 308 proofs and constructions](milestones/308-rebuilding-two-arms/README.md)

## How different must a 192-edge snake be?

Delete any single step from a hypothetical 192-edge snake and compare the remaining 191 steps with any of the 131 archived 191-edge snakes, allowing reversal and renaming of axes. **At least three aligned steps must differ, and their unequal pairs must involve at least five distinct axes.** All 19,014,912 projected insertion cases were resolved. A separate theorem characterises exactly which prescribed adjacencies can be realised inside a four-dimensional coordinate fibre. [Round 307 theorems, proof and constructions](milestones/307-escaping-the-projection-family/README.md)

## Which six coordinates determine an archived snake?

Exactly 4,925 snakes of at least 189 edges have a 168-edge interval whose six-coordinate projection occurs in the final catalogue. Repeated reconstruction grew 3,422 starting shapes into 3,752 at 189 edges. It also recovered all 1,042 archived 190-edge snakes and all 131 archived 191-edge snakes. Seven explicit 189-edge constructions escape this entire family when a shorter interval is retained. [Round 306 theorem and constructive examples](milestones/306-joining-interior-segments/README.md)

## Which short segment must change to reach 192?

The longest initial and final segments of a prospective 192-edge snake that occur anywhere in the 131 archived 191-edge snakes must leave at least **five consecutive edges** between them. The two ends may be copied from different donors under any cube symmetries. Both a three-edge and a four-edge middle were exhausted at every possible split. [Round 305 theorem and constructions](milestones/305-rebuilding-the-middle/README.md)

Using the larger archive of all 1,173 donors at 190 and 191 edges, two independently placed segments cover at most **181 consecutive edges** of a possible 192-edge snake if either piece contains an endpoint of its donor. This holds wherever the joined interval occurs. [All 181 splits and the eight-dimensional construction](milestones/305-rebuilding-the-middle/construct/README.md)

Every 150-edge interval in a hypothetical 192-edge snake must contain a 15-edge segment absent from all 131 archived 191-edge donors. At least **43 of its 145 consecutive 48-edge segments** must also be absent. In eight dimensions, a single suboptimal 96-edge donor supplies pieces of lengths 18, 79 and 1 that reconstruct a 98-edge snake. [Verified 98-edge construction](milestones/304-missing-windows/three/q8-98-construction.json) · [150-edge middle theorem](milestones/303-regrowing-local-arms/README.md) · [Round 304 counts and bridges](milestones/304-missing-windows/README.md)

Any 192-edge snake must contain a 15-edge segment absent from all 131 archived 191-edge snakes, even up to reversal and cube symmetry. If every 14-edge segment still occurs, at least one 15-edge segment must be one of 33 explicitly listed shapes. [Round 300 result and reconstruction proof](milestones/300-recutting-188/README.md) · [The 33 shapes](milestones/300-recutting-188/arms/departures-15.json)

## Recognising the archive by a single coordinate split

Every 192-edge snake must omit at least one of the 95 majority-parity vertices of each of 6,558 specified 188-edge snakes, in every placement. This remains true even when the visiting order and all vertices of the other parity are free. Among these 6,558 shapes, exactly 96 admit two further edges separately at either end. They are precisely the 188-edge arcs of the published 192-edge coil. [Round 300 theorem and independent census](milestones/300-recutting-188/README.md)

A 191-edge snake is one of the 131 archived shapes exactly when it contains a 189-edge segment whose two occupied halves in some coordinate direction both occur in the final catalogue of 22,526 facet shapes. Every hypothetical 192-edge snake must avoid this condition for each of its four 189-edge windows in all nine directions. Repeated facet joining, with all intermediates at least 189 edges long, reaches exactly 3,789 shapes. Its maximum is 191. Every record improvement by this construction must pass through 188 edges or fewer. [Round 299 theorem and complete census](milestones/299-generated-facets/README.md)

Among all nine-dimensional snakes of at least 190 edges, exactly the 1,173 archived 190- and 191-edge shapes have a coordinate split in which both occupied halves belong to the catalogue of 8,278 facet shapes. The threshold is sharp. An explicit 189-edge snake made from two catalogue facets produces new shapes when split in another direction. A sample of 64 such snakes supplied 264 new facet shapes for the continuing search. [Round 298 theorem, sharpness example and full census](milestones/298-facet-reconstruction/README.md)

## How many coordinates must change to reach 192?

A snake of at least 192 edges must differ from every isometric copy of each of the 131 archived 191-edge snakes across at least eight coordinates. Each of the 18,864 seven-dimensional face replacements has exact maximum 191 when its exterior is fixed. The analogous repair in eight dimensions can require one, four, six or all eight coordinates, depending on the 96-edge starting shape. [Round 297 theorem, worked example and certificates](milestones/297-bridge-48/README.md)

## Bridge reduction in Round 296

At the fixed 81-vertex middle of placement 88, every snake of at least 191 edges through vertex 305 can switch to vertex 48 with the same length and both tails intact. To search these two middles for 192 edges, it suffices to search through 48. Calculations also exclude 186 of the 192 inherited eight-vertex prefix shapes. Explicit 181- and 177-edge constructions depart from every such prefix on both sides. The project paused after the independent certificate replay. [Theorem, proof and constructions](milestones/296-escaping-inherited-prefixes/README.md)

## Shortest connectors in Round 295

Across six placements of two retained runs, the marked example admits 1,190 different shortest middle shapes. With both tails taken from independently aligned 190- or 191-edge donors, the exact maximum is 190. This maximum persists when an inherited tail needs to match only eight consecutive vertices at the free end of each run. With arbitrary tails, 1,062 of the 1,190 fixed middles exclude 192 edges. The other 128 remain open, including both one-vertex bridges at start 88. [Round 295 results and constructions](milestones/295-short-connectors/README.md)

The earlier reconstruction that keeps 128 prescribed vertices reaches exactly 117 archived shapes from the marked example. Every step preserving at least 191 edges stays within the archive. [Round 292 and the eight-dimensional comparison](milestones/292-rebuilding-a-free-block/README.md) and [Round 293 and the graph of moves](milestones/293-iterated-free-block-reconstruction/README.md)

[Active route](further-research/routes/ACTIVE.md) and [long-term goal](further-research/routes/RESEARCH_GOAL.md)

## Explore the repository

| To find | Open |
|---|---|
| Recent results by research question | [Milestone guide](milestones/README.md) |
| A particular numbered round | [Complete round index](milestones/CATALOG.md) |
| The open construction cases | [Current research handoff](handoff/CURRENT_STATUS.md) |
| Witnesses, proof records and search programs | [Workspace map](WORKSPACE.md) |
| Earlier checkpoint reports and ledgers | [Historical documents](docs/history/README.md) |

The manuscripts are by Iori Hironaka, Tommy Ma and Steven Zhan.
