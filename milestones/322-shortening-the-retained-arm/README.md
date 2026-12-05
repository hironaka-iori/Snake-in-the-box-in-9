# Round 322 · Shortening the retained eight-dimensional arm

**Every 94- or 95-edge interval of the five specified 96-edge donors has exact nine-dimensional containment maximum 191.** At length 191 an intact donor must occur at an endpoint, and its opposite arm has exactly five possibilities up to cube isometry and reversal. Across the five donors these are precisely archive records 0–24. Both outside arms and all nine coordinates are free in the containment theorem. [Window-by-window proof and constructions](windows/README.md) · [Independent reconstruction of the equality cases](audit/equality-audit.json)

| Retained edges | Ways to choose an interval across the five donors | Inequivalent interval shapes | Longest containing snake |
|---:|---:|---:|---:|
| 96 | 5 | 5 | 191, with five attainers per donor |
| 95 | 10 | 9 | 191 |
| 94 | 15 | 13 | 191 |

At the first 95 edges of donor 49 or 69, equality forces the missing edge back into the snake. A 191-edge path retaining that prefix must therefore be one of the five attainers of its intact donor. For shorter intervals the attaining 191-edge witnesses from the table still supply lower bounds. The computer-aided upper proofs enumerate possible occupations of the original facet and use checked propositional refutations for the opposite facet. A longer snake containing one of the intervals can always be cropped to exactly 192 edges while retaining the interval. [Attaining paths and archive comparisons](windows/attainment.json) · [Coverage and refutations](windows/coverage.json)

## Which shorter arms permit a return?

Fix the eight-dimensional facet containing the retained interval. A nonterminal return means that after leaving this facet the path visits it again and subsequently leaves it again. Such a visit needs at least three consecutive native vertices. Returning to a single vertex and leaving it immediately repeats the vertical edge. A two-vertex visit creates a square chord. Distinct visits must be nonadjacent to each other and must avoid the retained path and its neighbours.

In a snake of at least 192 edges, no 93-edge interval of the five donors permits such a return. At 92 edges, all four removed edges must come from the same end. The native run containing the retained interval then has exactly 92 edges. There are ten labelled end intervals, nine shapes and fifteen possible original-facet occupations. Every surviving occupation consists of the retained run and one additional path of three or four vertices. The snake crosses between facets three or four times. At exactly 192 edges the two facets must contain 96 and 97 vertices. These are necessary geometric conditions. [Packing proof, attainment at other lengths and independent enumeration](audit/README.md) · [Native configurations](audit/native-return-families.json)

## Rebuilding after folding two directions

Merging two coordinate directions by their exclusive OR converts any candidate into a walk in the eight-cube. A system of binary equalities and inequalities decides exactly whether it lifts to an induced nine-dimensional path. The pairwise distance equivalence passed Lean 4.19. The proof counting the lifts and the native searches are recorded separately. [Folding theorem and search methods](fold/README.md) · [Lean receipt](fold/lean.json)

The 25 optimisers for the five intact arms are also exactly the archived 191-edge paths expressible as two induced eight-cube paths in any fold. Allowing a single bridging edge between consecutive pieces, the minimum number of pieces is two for 25 records, three for 88, four for 14 and five for four. The last four are records 121, 122, 125 and 126. Both the archive of 131 paths at 191 edges and the larger archive of 1,042 paths at 190 edges are closed under changes of sheet alone. In eight dimensions the analogous operation gives five 96-edge shapes outside the eleven reference donors. [Individual decompositions](fold/pieces-records-0-131.json) · [Recolouring and comparisons](fold/recolouring.md)

**Any 192-edge target differs from every archived 191-edge donor beyond a single 43-edge replacement in every coordinate fold.** For each possible block of 43 old edges, the calculation allowed its replacement by any 44-edge nine-cube path, free translation of the suffix, and all consistent lifts of both exterior step sequences. Every case closed. Two mathematically different enumerations verified the same 222 positive placements when recovering 191 from seven shorter control paths. The span bound also excludes a terminal 148-edge folded match between a 192-edge target and a record. [Full 43-edge replacement ledger](fold/free-records-0-131-43-1-all-512-350000.json) · [Argument and constructive controls](fold/README.md)

The unrestricted project interval is $191\leq a(9)\leq230$. The lower endpoint has an explicit witness. The upper endpoint is the contributor’s audited theorem at revision `3f1316a16c2950387cfbe82376d0d29cfe14cafb`. An independent full dependency rebuild remains pending. [191-edge witness](../../outputs/snake9_witness.json) · [Contributor audit](https://github.com/hironaka-iori/Snake-in-the-box-in-9/blob/3f1316a16c2950387cfbe82376d0d29cfe14cafb/milestones/37-230-feasibility/audit230/final-audit.txt)
