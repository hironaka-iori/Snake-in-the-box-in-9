# Rebuilding the opposite facet of donor 59

The construction holds a specified interval of the labelled 96-edge donor fixed in the native facet. A second native component has at least two edges and crosses into the opposite facet at both tips. All the interior vertices of this second component therefore belong to a genuine nonterminal return.

The search first joins a tip of the main native run to a tip of the second native component through the opposite facet. It then attaches available internal intervals from the five extremal opposite partners of the complete donor, or from a recorded 179-edge returning path. The beam search grows either end in the opposite facet and reroutes sections between fixed attachment points. The subsequent SAT search retains a sample of occupied opposite sites while choosing the remaining sites freely. The finite beams, sampled vertex constraints and solver time limits give constructive evidence only. All retained vertex sequences are checked by the previous round's independent all-pairs Hamming-distance verifier.

## An obstruction to retaining an old partner

For the donor's last 91 edges, fix the exact native occupancy and crossing sites. The three possible returning components have vertex sequences `0,8,12`, `8,12,14` and `0,8,12,14`. Each admits three choices for the crossed tips of the main run. These nine configurations can be checked directly in the labelled cube; the native run begins at 22 and ends at 36.

For a chosen interval of an old opposite partner let the forced set consist of its opposite vertices, all native vertices and the opposite copies of the crossing sites. Every non-crossing native vertex forbids its opposite copy. The forced vertices must induce an acyclic graph of maximum degree two. Each designated endpoint has degree at most one. For every vertex already at its allowed degree, delete any optional neighbour. All forced vertices must then belong to one connected component of the remaining graph. If this component has colour-class sizes $a,b$, a path in it has at most $2\min(a,b)+\mathbf{1}_{a\ne b}$ vertices. These are necessary conditions for any freely rebuilt completion. Once every interval of a given length fails, every longer retained interval also fails by containment.

The coordinates of each partner are fixed by its verified placement against the complete donor. Paths obtained by placing that partner elsewhere can have different compatibility. A surviving interval in this calculation only passes the necessary conditions.

Across all nine charts and five partners, every interval of 36 or more edges is impossible. With both main tips crossed, every interval of 32 or more edges is impossible. The partner-specific bounds, in the order of archived paths 4, 13, 15, 18, 24, are in [the enumeration](partner-retention.json). At the first excluded lengths for each of the 45 combinations, 2,890 intervals force a vertex of degree three, 17 force a cycle, 15 use a forbidden opposite copy and two put required vertices in different connected components. These exclusions apply at any target length.

## Checked constructions

| Retained donor interval | Edges in snake | Edges in its successive facet runs | Pairs checked |
| --- | ---: | --- | ---: |
| [First 92 edges](construction-59-0-92-323.json) | 184 | 92, 19, 3, 67 | 17,020 |
| [First 91 edges](construction-59-0-91-323.json) | 182 | 91, 20, 3, 65 | 16,653 |
| [Last 91 edges](construction-59-5-91-323.json) | 179 | 91, 13, 2, 70 | 16,110 |

Each path makes three additional edges by crossing between the two facets. The 92-edge interval reproduces the previous 179-edge construction as its initial graft. The [bounded SAT search](sat-construction-59-0-91-323.json) around the 182-edge construction attempted 46 pinned systems and supplied no improvement.

## Reproduction

Run `python -B milestones/256-two-exchange-parents/run.py milestones/323-return-at-91/construct/campaign.py` from the repository root. Each construction contains the native interval, labelled vertices in order, facet-run lengths, the initial path, search counts and verification pair count. The SAT repair reports sampled outcomes separately. Search order and results can vary slightly with wall-clock limits. The partner-retention enumeration is deterministic.
