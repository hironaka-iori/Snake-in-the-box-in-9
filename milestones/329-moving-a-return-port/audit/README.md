# Native symmetries, archived completions and necessary opposite-facet changes

Each of the 50 labelled choices specifies the entire native occupied set and the opposite mirrors of both ends of the exchanged run. All other opposite sites are free. Native coordinates are the low eight bits, and the opposite mirror of native site \(v\) is \(v+256\).

## Forty-five distinct placements up to cube symmetry

There are **45 isometry classes** of these native sets with their two specified crossings. For each move number from 0 through 4, the choices on `near190-initial` and `records-initial` of that same number are equivalent. These five pairs are the only identifications. The classification of the native sets alone gives the same partition. An attaining map to canonical coordinates is supplied for every label. [Class memberships and maps](classes.json)

Choose each longest component of the native forest in each traversal direction. Translate its first site to zero and number the used coordinates by their first occurrence on the component. Complete the coordinate assignment in every possible way, then take the least encoded pair of native support and crossing sites over these choices. Every native isometry preserves this construction. Equality of two encodings explicitly supplies the isometry between the specified pairs. A second calculation checks each pair of labels directly by embedding a longest component and inspecting the rest of the support. [Canonicalisation](classes.py) · [Pairwise replay](replay.py)

Exactly one choice has native support isometric to any of the ten Round 328 exact-occupation certificates. It is `near190-any/0`, the shift from 180 to 133. Its specified crossings are at 133 and 181. Round 328’s 191-edge exclusion for that support requires crossings at **36 and 42 as well**. The exclusion applies when both are imposed. A checked 106-edge path in the present family omits the mirror of 42 and a 109-edge path omits the mirror of 36. The separate 192-edge Round 328 certificate with a free native exterior requires three placed segments, including the intact 34-edge return. None of the 50 supports contains an isometric copy of all its compulsory sites. These conclusions cover every embedding of the required native sites in the specified support. [Old proof conditions](../../328-rebuilding-a-near-record-double-return/audit/README.md) · [Transfer comparison](classes.json) · [Two ordered examples](independent.json)

## A 189-edge construction

The family `records-initial_two_short/3` occurs in two of the 3,754 original 189-edge shapes, at indices 1114 and 1536. The supplied sequence is a placement of index 1114. Its 190 vertices are distinct. Of their 17,955 unordered pairs, exactly the 189 consecutive pairs are adjacent. The other 49 labelled choices have no representative in the 5,394-shape Round 322 catalogue. No choice occurs in its 1,042 snakes of length 190 or its 131 snakes of length 191. These absence results concern the catalogue. [Aligned 189-edge construction and complete search counts](archive-matches.json) · [Pairwise verification](witnesses.json)

For each archive shape the search visits both facets in every coordinate direction. It projects each chosen facet onto eight bits and compares the sizes of its induced path components with the prescribed sizes. For each surviving native set it computes the canonical coordinates, considering every attaining map on the target support to cover its automorphisms. The opposite mirrors of the two tips must both occur under that map. [Enumeration](archives.py) · [Input catalogue and ordering](../../327-releasing-a-tip-for-two-returns/nearby/README.md)

## Opposite-facet edits forced at 191 and 192 edges

| Source choices | Minimum length | Old opposite sites necessarily removed, at least | New opposite sites necessarily added, at least |
|---|---:|---:|---:|
| All four moves on the primary 190-edge source, index 883 | 191 | 4 | 5 |
| Same four moves | 192 | 6 | 8 |
| All thirty moves on the four labelled 191-edge source placements | 191 | 5 | 5 |
| Same thirty moves | 192 | 7 | 8 |

Round 311 proves that a snake of at least 192 edges overlaps any parity of any placed archived 191-edge snake in at most 92 sites. At length 191 an overlap of at least 94 sites forces membership in the 191-edge archive. The preceding catalogue search rules out such membership for all 50 families. Hence 93 is the corresponding overlap ceiling at every length from 191 upwards. [Parity theorems](../../311-changing-a-parity-class/parity/README.md)

To localise these omissions, fix the new native set and both required mirrors. First remove from the original opposite facet every site whose inclusion alone would give a vertex of degree three or induce a cycle with these fixed sites. On each parity compare the union of all remaining original opposite sites and the fixed vertices with a placed archived 191-edge snake. Any overlap above the relevant ceiling forces that many further deletions of old opposite sites on that parity. The two parities may use different reference placements. Since native occupation size is preserved, the difference between opposite additions and removals is the gain in path length. The table gives necessary counts. Their attainment at the target length remains open. The saved placements are sufficient to prove every entry, without an exhaustive nearest-donor search. [Per-move bounds and attaining reference placements](far-edits.json) · [Derivation](far_edits.py) · [Independent numerical replay](independent.json)
