# Snake-in-the-box in nine dimensions

A snake is a path through a hypercube in which two vertices are neighbours exactly when they are consecutive on the path. Its length counts edges. The question is how long such a path can be in the nine-dimensional cube.

**The exact maximum is open. The reviewed bounds are $191 \le a(9) \le 230$.** The 191-edge witness contains 192 distinct vertices. The upper bound comes from a contributor's completed proof and saved audit. An independent rebuild of its full dependency chain is pending. [191-edge witness](outputs/snake9_witness.json) · [Contributor’s 230-edge audit](https://github.com/hironaka-iori/Snake-in-the-box-in-9/blob/5ea6190e291aefcb9eea3c3b2a3636bd0e0972ee/milestones/37-230-feasibility/audit230/final-audit.txt)

The short explanation compares 96- and 98-edge parents. The full paper gives the construction and the proofs. [Short explanation (PDF)](paper/pdf/snake9_frontier_explanation.pdf) · [Full paper (PDF)](paper/pdf/snake9_research.pdf) · [Manuscript sources and verification](paper/README.md)

## Latest result · Round 291

A snake of at least 192 edges can share at most 188 of the 192 vertices of any archived 191-edge snake, even after a cube symmetry. For shape 191-9 the maximum possible overlap is bounded above by 183. The enumeration and an independent full-cube calculation cover all 131 archived shapes. Keeping either of two specified sets of 68 and 69 actual vertices of 191-9 also gives exact maximum 191, with both endpoints and the visiting order free. [Round 291 and its scope](milestones/291-simultaneous-projected-detours/README.md) · [Archive-wide verification](milestones/291-simultaneous-projected-detours/archive-overlap/README.md) · [Releasing one retained site](milestones/290-releasing-a-projected-site/README.md)

Paused after Round 291. [Active route](further-research/routes/ACTIVE.md) · [Long-term goal](further-research/routes/RESEARCH_GOAL.md) · [Other routes](further-research/routes/README.md)

## Explore the repository

| To find | Open |
|---|---|
| Recent results by research question | [Milestone guide](milestones/README.md) |
| A particular numbered round | [Complete round index](milestones/CATALOG.md) |
| The open cases at the pause | [Current research handoff](handoff/CURRENT_STATUS.md) |
| Witnesses, proof records and search programs | [Workspace map](WORKSPACE.md) |
| Earlier checkpoint reports and ledgers | [Historical documents](docs/history/README.md) |

The manuscripts are by Iori Hironaka, Tommy Ma and Steven Zhan.
