# Replacing one opposite connector of an aligned 191-edge snake

**The exact maximum is 185 edges for each of the four aligned 191-edge paths when one internal opposite-facet connector is rebuilt and the 35-edge longer return moves outside its original 348-member exchange component.** Choose any of the 510 other maximal native returns, in either orientation. Keep the remaining native runs fixed in their original order and orientation, including the 13-edge short return and the 12-edge arm extended by 42. Choose any internal opposite run for replacement by an arbitrary opposite path connecting the new crossing sites. All the other opposite runs, including any exterior fragments, keep their complete ordered vertex sequences.

| Far support of the original 191-edge path | Original longer-return index | Outsiders attaining 185 | Completions |
| ---: | ---: | --- | ---: |
| 507 | 569 | 563, 565 | 72 |
| 564 | 392 | 378, 408 | 72 |
| 593 | 392 | 378, 408 | 72 |
| 596 | 392 | 378, 408 | 72 |

Each row admits eight combinations of outsider, orientation and connector. Four of its 72 completions attain 185. The counts are separate for each ordered original path. Outsider 383 attains 181 edges in this construction using support 593. [Four aligned witnesses](../archive/README.md) · [Counts by length and placement](one-bridge-replay.json) · [181-edge sequence at 383](witness-181-3171fed51b.json)

For each possible replacement, retain the two ordered fragments to either side of the deleted connector, including the new crossing sites. A repeated vertex, nonadjacent successive pair, or additional adjacent pair makes the fragments incompatible. Every new internal vertex must lie in the opposite facet and have no contact with the fixed fragments except their exposed endpoints. Starting from one endpoint, append each unused permitted neighbour whose only contact with the partial connector is its end. On reaching a neighbour of the other endpoint, the connector must stop there to avoid a chord. This enumerates all allowable replacements. A second implementation rechecked all four counts independently, directly checking the two fragment orders and their induced adjacencies before enumerating the remaining routes. [First enumeration](one_bridge.py) · [Independent full enumeration](replay.py)

In support 507, the 185-edge constructions rebuild opposite connector 5, between vertices 331 and 298. They retain the complete connectors between 457 and 417 and between 434 and 378. Both native replacements yield explicit starting points for releasing a second connector. In support 593, the 185-edge construction for 408 rebuilds connector 2 between 331 and 298. Every saved sequence was independently checked for distinct vertices, its complete set of distance-one pairs, the four exact native components and both designated nonterminal returns. [185 edges at 563](witness-185-c3074ed20a.json) · [185 edges at 565](witness-185-ba61c8b1d9.json) · [185 edges at 408](witness-185-86ff343b92.json) · [Independent witness checks](witness-checks.json)

Two exploratory variations allowed a local alteration of a retained opposite corner, or a rotation and regrowth at a global end. Neither produced a longer witness in the recorded trials. Their results do not contribute to the one-connector exclusion. [Corner modifications](detours.json) · [Endpoint moves](rotations.json)
