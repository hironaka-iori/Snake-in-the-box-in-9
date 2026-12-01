# Independent checks of generated facets and their joins

The catalogue consists of the 8,278 Round 298 facet classes followed, in file order, by the entries in the Round 299 generated catalogue. All lengths count edges.

- [Catalogue verification](catalogue.py) checks the original placement and inducedness of every cited 189-edge parent. It maps each generated facet from the parent’s coordinates onto its stored representative, compares it with the original classes and earlier additions, and checks that all eighteen facets of every sampled parent occur in the combined list. A source with `previous` refers to the earlier sample in Round 298. A source with `source` gives the parent file, row, coordinate and bit value.
- [Join enumeration](census.py) uses the independent Round 298 crossing-set enumerator. For each possible pair of crossing sets it matches the Hamming-distance data, exhausts the remaining coordinate permutations and translations, checks the exact crossing edges, and checks connectivity. Python independently compares every vertex pair of each positive witness and verifies that its two occupied facets are exactly the specified sets. The difference from the audited original enumeration counts precisely the pairs involving a generated facet.
- [Parent census](parents.py) enumerates the original 8,278-class catalogue at a threshold of 189 edges. It checks the original multiplicities at 190 and 191 and compares the exact 189-edge shape set with the primary parent ledgers. Each matching source has a cube map, allowing reversal of the complete ordered path.

The default join threshold is 192. A run at 191 also compares the known maximisers with their original counts. The native search assigns each unordered pair of classes to one source index. If the two facets supply one endpoint each, this is the larger class index. If both endpoints lie in one facet, that facet is the source. A complete calculation visits every source index, including old indices paired with a newly generated facet.

To split a run, use `--start` and `--count`. The `--merge` option takes the files from adjacent, nonoverlapping index ranges and requires complete coverage. Each partial receipt contains hashes of its inputs.

## Results

The original 8,278-class catalogue yielded 1,981 placements of 189-edge snakes, representing exactly 912 distinct shapes. The complete set of ordered transition words agreed with the primary ledgers and the earlier sample of 64. The census gives an explicit isometry to a primary witness for every shape. [Parent verification](parents-189.json)

The 912 parent shapes supplied exactly 4,640 additional facet classes. The catalogue verifier checked 29,088 labelled facet occurrences across all recorded parent representatives, including repetitions, and verified a source map for every addition. The combined catalogue contains 12,918 pairwise inequivalent classes. [Catalogue verification](catalogue.json)

At the 192-edge threshold, 4,893,450 relative placements involving an additional facet matched the required sets of crossing sites. Every placement introduced a further crossing edge. Thus no join involving a generated facet reaches 192 edges. [Independent join counts](census-192.json)

## Iterated closure at 189 edges

[Full final census](closure.py) reconstructs the ordered final catalogue from the generation ledgers. It enumerates all allowed crossing sets, coordinate permutations and translations for any pair of these facets. Each reported snake has an explicit placement and an ordered list of vertices. The census supports the same index ranges and merge option as the initial census.

[Generation and closure verification](fixed_point.py) checks the constructive placements and the equivalence of their occupied facets to the stored representatives. For every snake from the independent census it identifies a recorded construction up to reversal, coordinate permutation and translation. It classifies all eighteen occupied facets of that snake. Its nine pairs of opposite facets give all ways to reconstruct its shape, since any choice of cutting coordinate in an isometric image corresponds to one of these nine cuts.

Starting with the archived snakes and their facets at level zero, a new snake first occurs one level after both sides of its earliest available cut. A facet first occurs at the earliest level of a snake containing it. The verifier checks both statements for every class. It also compares the totals of matching crossing sets, exact intersections and connected paths against the sum of the disjoint primary generation ledgers. The resulting closure concerns repeated joins at the floor of 189 edges starting from this specified archive.

The independent enumeration covered all 22,526 final facet classes. Of 4,965,545,535 relative placements matching the crossing sets, 52,740 had the required crossing edges as their entire intersection. Exactly 38,568 placements gave connected paths, representing 3,789 distinct snakes. The complete crossing counts and one explicit realisation per snake are in the [final census](closure-census-7.json).

All 68,202 labelled facet occurrences of the 3,789 snakes were classified. The fixed point contains 2,616 snakes of 189 edges, 1,042 of 190 edges and 131 of 191 edges, up to cube isometry and path reversal. The [generation and facet receipt](fixed-point.json) records the eighteen facet indices for every path, a coordinate map to its independently enumerated witness, and the first generation of each path.

| Generation | Newly reached snakes | Newly reached facets |
| ---: | ---: | ---: |
| 0 | 1,173 | 8,278 |
| 1 | 912 | 4,640 |
| 2 | 468 | 2,580 |
| 3 | 362 | 1,980 |
| 4 | 611 | 3,641 |
| 5 | 240 | 1,308 |
| 6 | 23 | 99 |
| 7 | 0 | 0 |

## Endpoint extensions and descent to 188 edges

For the 2,616 closed 189-edge snakes, 1,434 admit no extension, 832 reach exactly 190 edges and 350 reach exactly 191 edges. The extensions realise 807 archived 190-edge shapes and all 131 archived 191-edge shapes. None reaches 192 edges. The endpoint verifier reconstructed each snake from its final facet placement and checked the 912 earlier classifications individually. [Full endpoint receipt](closed-endpoints.json)

Lowering the floor for one generation to 188 edges gives a constructive exit. Recutting 64 verified 188-edge joins supplies 437 facet shapes outside the closure. The facet with index 22,543 comes from parent row 1, coordinate 4, side 0. Joining it to closed facet 7,544 gives a 189-edge snake whose transition word differs from all 2,616 closed shapes. All indices are zero-based. [Descent and return verification](descent-exit.json)
