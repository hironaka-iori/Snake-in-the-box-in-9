# Other construction routes

The [active route](ACTIVE.md) rebuilds arms in the full cube. The following alternatives were recorded for later comparison.

| Approach | Evidence and next question |
|---|---|
| Match perpendicular catalogue facets | If one known facet is prescribed for each of $k$ distinct coordinates, their union leaves a single coordinate face with $2^{9-k}$ unconstrained vertices. For $k=9$ only one vertex is unspecified. It remains to enumerate mutually consistent labelled facet placements and to decide which resulting occupancies are snakes. [Round 298](../../milestones/298-facet-reconstruction/README.md) |
| Replace a seven-dimensional middle and free the four outer pieces | A fixed 47-edge middle has 1,108 disjoint partners of the same length. The four nearest unresolved replacements each delete and add three vertices. Test their possible joining sites. [Middle census and exclusions](../../milestones/247-relative-middle-placements/README.md) |
| Use two or more crossings | Prescribe compatible pieces in alternating faces, or use the crossing pattern of the five archived joins outside the congruent-middle family. Retained pieces in the same face must also avoid unwanted adjacencies. [Dimension lifts](../../milestones/188-dimensional-constructions/MATHEMATICAL_NOTE.md) · [Two-crossing frontier](../../milestones/230-two-crossing-frontier/) |
| Reroute one or two windows | Release a contiguous segment and its neighbours, or shorten one window to make room to lengthen a second. With fixed endpoints the length change of a window is even. [Earlier reroutings](../../milestones/195-shortened-reroutings/) · [Coupled crossings](../../milestones/223-coupled-four-crossings/) |
| Open a coil or reconnect several components | Preserve a shorter arc of the 192-vertex coil, change the cuts, or reconnect induced path components. Long retained arcs have already been searched. [Coil opening](../../milestones/243-coil-opening/README.md) · [Published snakepit constructions](https://arxiv.org/abs/2607.15270) |
| Change the starting path | Use independent 190-edge seeds, new eight-dimensional shapes, or partial transition sequences. Direct growth and beam search can generate candidates. Each candidate needs a complete induced-path check. [190-edge parents](../../milestones/244-190-path-construction/README.md) · [Free endpoints](../../milestones/245-free-endpoint-reconstruction/README.md) · [Parent diversity](../../milestones/199-parent-diversity/) |
| Search for symmetric paths | Impose a coordinate isometry or repeated transition pattern on a construction and check all adjacencies across pieces. A proof for a symmetric family leaves general paths open. [Symmetry placements](../../milestones/197-symmetry-placement/) · [Cyclic symmetry](../../milestones/204-cyclic-symmetry/) |

## Retaining the central 89 edges

The 192-edge case left by Round 284 has odd endpoints and omits the old left neighbour of the central 89-edge interval. Its two ends may grow anywhere in the nine-cube. The saved search and incomplete branch remain available if this route is resumed. [Round 284 partition](../../milestones/284-unrestricted-93-edge-middle/branches.json)
## Further facet joins after Round 300

Allow a second 188-edge intermediate on a construction branch and draw from the 54,079 available facets. Recut each additional 188-edge path in all nine directions and try the new facets at 192. The complete single-188 generation and all subsequent returns at 189 or above yield no additional 190- or 191-edge snake. [Construction-tree theorem](../../milestones/300-recutting-188/README.md)

