# Round 297. How many coordinates must change to improve a 191-edge snake?

**Eight-coordinate theorem.** Let $A$ be any isometric copy of any of the 131 archived 191-edge snakes in $Q_9$. If $P$ is any snake of at least 192 edges, its changed vertices $V(A)\mathbin{\triangle}V(P)$ vary in at least eight of the nine coordinates. Equivalently, no replacement confined to a coordinate $Q_7$ can improve any archived example. Endpoints, order, and both tails may all change.

Here a coordinate varies if the set of changed vertices contains both bit values in that position. Thus the conclusion concerns the smallest coordinate face containing the additions and removals. It makes no assertion about the number of vertices changed. The comparison covers every translation, coordinate permutation and reversal of the archived snakes. Other possible 191-edge shapes are outside the scope of the archive. [Complete coverage audit](dispersion-audit.json) · [Archive](../../work/bank9.json)

## Proof

Fix two coordinates and prescribe their bit values. This selects one of $4\binom92=144$ seven-dimensional faces. Prescribe every occupied and every empty site outside this face exactly as in the donor. A longer snake whose edits lie inside it then corresponds to a completion with at least 193 vertices. This lower threshold tests all longer lengths directly. In particular, the proof never shortens a putative path in a way that might change its exterior.

| Evidence for impossibility | Labelled cases |
|---|---:|
| Exhaustive binary decisions on the sites of a face, with independently replayed exclusion trees | 17,032 |
| Exclusions in the graph obtained by contracting the occupied exterior, with replayed LRAT certificates | 10 |
| Transfers to a directly excluded case by a checked isometry of the mutable face | 1,822 |
| **Total** | **18,864** |

The first calculation maintains path degree at most two, at most two endpoints, connectivity and absence of cycles. The parity counts bound the size of an alternating path. Its proof records both choices at each remaining branch. The second calculation contracts the exterior and bounds occupancy in four-dimensional subfaces. Its verifier reconstructs the constraints, checks the local bounds by enumeration and replays the final contradiction. Independently reconstructed boundary data verify every transfer. [Native replay](patch-audit-archive-c2.json) · [Ten contracted cases](patch-sat-archive-c2-audit.json) · [Interface maps](interfaces-archive-c2-audit.json) · [Case-by-case references](coverage.json)

If the changed vertices had two constant coordinates, they would lie in one of those 144 faces of the donor. Every donor contributes all 144 faces. Coordinate permutations and bit flips carry faces to faces and preserve induced paths, proving the result for every isometric copy. The donor itself attains 191 in every one of its fixed-exterior problems, so the maximum in **each** of these 18,864 problems is exactly 191.

At 191 edges a much smaller change can produce a different archived shape. In donor 191-0 replace 37 by 52 between 36 and 53. This gives shape 191-1, still with 191 edges. The two changed vertices differ only in bits 0 and 4. [Both complete paths](equal-length-switch.json)

The authors of the 131-shape archive found record snakes using repeated random reconstructions of small subcubes. Their process permits intermediate configurations with several disconnected paths. The theorem above bounds the result of a single reconstruction from an archived shape. A sequence of reconstructions can change vertices in different faces. [Original research, Sections 4 and 6](https://arxiv.org/abs/2607.15270) · [Authors' archive](https://github.com/Math-AI-Caltech/Snake-in-the-Box)

## A boundary theorem for reconstruction in any dimension

Fix the exterior occupied set of a coordinate face. Its components must be paths, including possible single vertices. Mark as forbidden each site in the face adjacent to an internal vertex of an exterior path. For each outside component record the usable face sites adjacent to its ends, retaining repeated incidences and components with no such sites.

A proposed inside set completes the snake precisely when it avoids the forbidden sites and the following multigraph is a nonempty path. Contract each exterior component to one vertex, retain the cube edges of the inside set and attach the selected sites by every recorded incidence. Contraction preserves connectivity and cycle rank. An outside vertex can have at most one neighbour in the face, so the boundary data also account for all possible degree violations. Equal boundary data up to a face isometry give a bijection of completions. Their lengths differ by the difference between the two exterior vertex counts. [Detailed proof, examples and relation to TRiEDGE](boundary-method.md)

## The exact eight-dimensional comparison

For each of the eleven archived 96-edge snakes, minimise the dimension of a coordinate face containing all changes to some 98-edge snake. Both endpoints and the order may change. These are exact minima over every possible 98-edge snake and alignment.

| 96-edge donor | Minimum face dimension | Facets permitting a repair | Six-dimensional faces permitting a repair |
|---|---:|---:|---:|
| 15 and 17, each | 1 | 7 | 21 |
| 16 | 4 | 4 | 6 |
| 901 | 6 | 2 | 1 |
| 30, 49, 59, 69, 73, 99 and 114, each | 8 | 0 | 0 |

A repair with $c$ constant coordinates belongs to at least $c$ facets and $\binom c2$ six-dimensional faces. The exhaustive facet decisions therefore bound $c$, and explicit 98-edge paths attain every displayed minimum. Donors 15, 16 and 17 are the three length-96 windows of Carlson's path. Donor 901 is a different shape. In its given labelling, replace the initial vertex 131 by the pair 0, 1, retain the old path from 3 to 70, then append 78. This yields Carlson's 98-edge snake. The four changed sites are $0,1,78,131$. Only bits 4 and 5 are constant on those four sites, so the smallest containing face has dimension six. [Lower bounds and explicit paths](control-dimensions.json) · [Two repairs of 901](face-controls-901.json) · [Facet certificates](face-controls-audit.json) · [Six-dimensional face certificates](patch-audit-controls-c2.json)

## The marked middle through 48

For the prescribed 81-vertex middle at placement 88, the unrestricted maximum through 48 is between 190 and 196 edges. A certificate excludes 197 or more even with both tails rebuilt. The upper bound applies to the corresponding middle through 305 by the Round 296 switch theorem. Any completion through 48 of length at least 191 must change the occupied set on both sides of **every** coordinate relative to each of the three checked starting paths of lengths 190, 182 and 181. The conclusion uses the fixed middle. [Threshold audit](threshold-audit.json) · [All 54 facet decisions at each threshold](face-bridge-audit.json) · [Round 296 switch](../296-escaping-inherited-prefixes/README.md)

Holding the complete right tail fixed in 140 further constructions gave 83 cases with an independently verified exact maximum on the left. The best path from this search that avoided all recorded 192-level patterns had 181 edges. [Explicit search results](construct/ranked-right.json) · [Independent enumeration](construct/ranked-right-audit.json)

## What is already known about eight-dimensional face replacements?

Across the 131 donors, 361 of the 2,358 labelled choices of a fixed coordinate half already have exact reconstruction maximum 191. Direct certificate replay accounts for 242 choices in 94 distinct classes. A further 119 choices in 14 classes force patterns excluded in earlier rounds. The latter audit reconstructed the forced geometry and checked the saved historical proof digests and receipts. These results leave 1,997 labelled facet choices open in this round. [Direct facet decisions](face-archive-audit.json) · [Earlier-pattern transfers](face-transfers-audit.json) · [Catalogue and verified isometries](face-archive-isometries.json)

The global interval remains $191\le a(9)\le230$. Its upper endpoint comes from the contributor's certified calculation and saved audit. A fresh independent build of the full dependency chain remains outstanding. The marked construction route resumes by permitting edits on at least eight coordinate directions. [191-edge path](../../outputs/snake9_witness.json) · [Contributor's audit](https://github.com/hironaka-iori/Snake-in-the-box-in-9/blob/3f1316a16c2950387cfbe82376d0d29cfe14cafb/milestones/37-230-feasibility/audit230/final-audit.txt) · [Active route](../../further-research/routes/ACTIVE.md)

## Replaying the eight-coordinate theorem

From the repository root in PowerShell, the following commands replay the search trees, the boundary maps and the ten SAT certificates before assembling the result.

~~~powershell
$guard = 'milestones/256-two-exchange-parents/run.py'
$round = 'milestones/297-bridge-48'
python -B $guard "$round/patch_audit.py" archive
python -B $guard "$round/interface_audit.py" archive
python -B $guard "$round/patch_sat.py" archive --audit
python -B $guard "$round/coverage.py"
python -B $guard "$round/dispersion_audit.py"
~~~

The three theorems appear on PDF pages 193–195 of the [full paper](../../paper/pdf/snake9_research.pdf#page=193). The [short explanation](../../paper/pdf/snake9_frontier_explanation.pdf#page=30) gives the comparison and its implications on PDF pages 30–31. [Manuscript build records](manuscripts.json)
