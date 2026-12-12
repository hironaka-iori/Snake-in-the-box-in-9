# Transferring an opposite occupation between 35-edge returns

**A snake on placement 408 that omits opposite vertex 257 can be transferred without loss to placement 378.** Both statements concern the exact four native components with 42 present and 193 absent, the unique 13-edge shorter return, and both designated returns crossing at both tips. The two longer runs have the same tips 26 and 75. Their vertex orders differ only in the segment \(0,64,65\) at 408 and \(0,1,65\) at 378, up to reversal. Replace the native vertex 64 by 1. Its only neighbours in the new native support are 0 and 65, and its only possible opposite neighbour is 257, which is absent. All crossings and the complete opposite occupation are preserved. The checked 187-edge ceiling at 378 therefore applies to 408 without 257. Together with the checked refutation at 408 when 257 is present and its ordered 187-edge witness, this proves the exact maximum 187 at 408. [Native catalogue](../../331-rebuilding-the-longer-return/maximum-59.json.gz) · [Ceiling at 378](../../332-escaping-the-native-exchange-component/target/README.md) · [Round 333 decisions](../results.json)

Placements 563 and 565 also have the same pair of tips, 75 and 122. Their runs differ only at \(65,64,96\) and \(65,97,96\), respectively. A completion at 563 transfers to 565 if it omits opposite vertex 353. A completion at 565 transfers to 563 if it omits opposite vertex 320. Round 333 also has direct refutations covering this pair. The four placements do not share a single unrestricted opposite completion space under a relabelling of their marked graphs.

## Isometries and marked opposite graphs

For each native alternative, delete the opposite mirrors of its native interiors. Preselect the four mandatory opposite tips. A further site cannot have three selected neighbours; a nonmandatory native tip has its crossing as one such neighbour when selected. Joining the two opposite tips of one required native run would close a cycle. Delete those impossible sites as well. Let \(U\) be the remaining set, a necessary restriction on every completion.

On the graph induced by \(U\) in the opposite eight-cube, distinguish the eight crossing sites according to whether their run is required to be nonterminal. Four auxiliary vertices, again distinguished by that requirement, specify the matching of tips belonging to each run. This permits interchange of the two required runs or the two optional runs: all four native runs would still be present and their total length is fixed. The eight-cube isometries preserving the optional matching number 24. To enumerate them, assign the two optional pairs to themselves in either order and either orientation. The images of three differences from one chosen endpoint restrict which coordinates may be permuted, and the image of that endpoint determines the translation. No such map sends the required tip matching of 378 or 408 to that of 563 or 565. Within each of the two pairs of alternative placements, the identity is the only tip-preserving map. [All 24 coordinate maps](spaces.json)

There is also no port-type-preserving isomorphism between any two of the 858 marked graphs just defined, even if it need not extend to the cube. At each refinement step, recolour a vertex by the ordered pair consisting of its previous colour and the multiset of its neighbours' previous colours. Isomorphic marked graphs must have the same colour multiplicities. Across the 858 graphs there are 811 distinct multiplicity lists after one step and 858 after two. This distinguishes the marked graphs; additional constraints on a complete snake can still permit conditional transfers between them. [Graph construction and refinement](spaces.py)

## Conditional decisions for the remaining placements

Suppose a cube isometry maps the four matched pairs at a source placement to the four matched pairs at a target, preserving the two required pairs as a set. If the mapped opposite occupation avoids the interior mirrors of the target's native runs, it completes the target as well. Indeed, the graph obtained by contracting the four native paths has exactly the same edges between selected opposite sites and exactly the same incidences with the four native paths. Expanding the target's four paths preserves connectivity, all vertex degrees, both required returns and the total length.

It follows that a source snake exceeding a known target ceiling must use some site in the inverse image of the target's interior mirrors intersected with the source's \(U\). For example, at threshold 192:

| Source placement | Proved target used | Compulsory opposite site |
| ---: | ---: | ---: |
| 300 | 383 | 279 |
| 329 | 378 | 278 |
| 354 | 408 | 278 |
| 562 | 563 | 374 |
| 564 | 565 | 374 |

Among the 510 outsiders there are 1,060 directed transfers whose condition involves just one opposite vertex, covering 504 placements. They occur in both directions, with potentially different compulsory sites. The 144 connected components include six isolated placements. Starting with the five established ceilings at 378, 383, 408, 563 and 565, a recorded decision order leaves 141 new roots and makes at least one site compulsory at the other 364 placements **if every earlier placement in that order has already been excluded at the chosen threshold**. The counts with one, two, three and four earlier neighbours are 232, 104, 24 and 4. Earlier-neighbour certificates are required for each conditional exclusion. The transfers alone establish no new unrestricted placement ceiling. No pair of distinct supports had an unconditional transfer by the enumerated maps and admissible-site criterion. [Conditional order and required sites](dominance.json) · [Transfer calculation](dominance.py)
