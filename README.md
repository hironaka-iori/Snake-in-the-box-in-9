# Snake-in-the-box in nine dimensions

A snake is a path through a hypercube in which two vertices are neighbours exactly when they are consecutive on the path. Its length counts edges. The question is how long such a path can be in the nine-dimensional cube.

**The exact maximum is open. The reviewed bounds are $191 \le a(9) \le 230$.** The 191-edge witness contains 192 distinct vertices. The upper bound comes from a contributor's completed proof and saved audit. An independent rebuild of its full dependency chain is pending. [191-edge witness](outputs/snake9_witness.json) · [Contributor’s 230-edge audit](https://github.com/hironaka-iori/Snake-in-the-box-in-9/blob/3f1316a16c2950387cfbe82376d0d29cfe14cafb/milestones/37-230-feasibility/audit230/final-audit.txt)

The short explanation compares 96- and 98-edge parents. The full paper gives the construction and the proofs. [Short explanation (PDF)](paper/pdf/snake9_frontier_explanation.pdf) · [Full paper (PDF)](paper/pdf/snake9_research.pdf) · [Manuscript sources and verification](paper/README.md)

## Latest result from Round 294

Release sixteen vertices at each end of the marked 191-edge snake and a block of 80 vertices. In six placements the retained vertices split into two runs. Every way of connecting those runs found in the 191-edge archive gives one of 64 middle shapes. Even with both tails free to change, each of the 64 has exact maximum 191. The 190-edge archive supplies those same 64 middle shapes and 229 more. The unrestricted 192-edge question remains open for all eight placements. [Round 294 and the reconstruction evidence](milestones/294-wider-free-block/README.md)

The earlier reconstruction that keeps 128 prescribed vertices reaches exactly 117 archived shapes from the marked example. Every step preserving at least 191 edges stays within the archive. [Round 292 and the eight-dimensional comparison](milestones/292-rebuilding-a-free-block/README.md) and [Round 293 and the graph of moves](milestones/293-iterated-free-block-reconstruction/README.md)

Paused after Round 294. [Active route](further-research/routes/ACTIVE.md) and [long-term goal](further-research/routes/RESEARCH_GOAL.md)

## Explore the repository

| To find | Open |
|---|---|
| Recent results by research question | [Milestone guide](milestones/README.md) |
| A particular numbered round | [Complete round index](milestones/CATALOG.md) |
| The open cases at the pause | [Current research handoff](handoff/CURRENT_STATUS.md) |
| Witnesses, proof records and search programs | [Workspace map](WORKSPACE.md) |
| Earlier checkpoint reports and ledgers | [Historical documents](docs/history/README.md) |

The manuscripts are by Iori Hironaka, Tommy Ma and Steven Zhan.
