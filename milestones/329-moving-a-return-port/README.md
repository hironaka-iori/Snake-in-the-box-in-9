# Round 329. Moving the crossings of two returned runs

Retain the placed 47-edge segment of donor 59 in the 190-edge parent at archive index 883, or the placed 35-edge segment in the 191-edge parent at index 2. Keep every native component fixed except two designated nonterminal returns. An exchange removes one vertex from either return and inserts one previously unoccupied site of the same facet. The resulting component must remain an induced path of the same size, separated from all other native components.

**Across all 505 reachable native occupations of the 190-edge parent and all 1,044 of the 191-edge parent, reaching 192 edges requires omitting at least seven original opposite-facet vertices.** Both designated returns must cross at each end. The opposite-facet connectors, outer ends, order of the components and number of additional opposite vertices are unrestricted. Since the native vertex count is fixed, the respective parents require at least nine and eight new opposite vertices. These conclusions hold for every isometric image of either placed parent. [Enumeration and proof of the omission bound](repairs/README.md)

| Parent | Retained donor positions | Returned lengths | Reachable native occupations | Distinct joint pairs of tips |
| --- | --- | --- | ---: | ---: |
| 190, index 883 | 23–70 | 34 and 13 | 505 | 174 |
| 191, index 2 | 48–83 | 35 and 12 | 1,044 | 182 |

The first parent has 504 possible longer returns compatible with the original shorter one. Precisely one also allows the shorter return to change. This exceptional placement, state 263, admits at most 190 edges even when the whole opposite facet is available. Thus every completion of at least 191 edges across the 505 occupations keeps the original shorter return. In the second parent each of the 348 longer returns coexists with each of three shorter ones. Two independent enumerations agree on the graphs of legal exchanges. [Native exchange catalogues and independent replay](geometry/iterations/README.md) · [Checked full-facet decisions](closure/README.md)

## One exchange

Allow a single exchange that changes the tip pair of the selected run. Each primary parent has exactly four such choices. Prescribe both crossings of that run and its exact native occupation. Even with all other crossing choices and the opposite vertices free, each of the eight placements gives at most 190 edges. A 182-edge construction retains both nonterminal returns. Across eight different donor alignments, 50 labelled moves give 45 families up to isometry. One other family has an explicit archived 189-edge completion. [Certificates and 182-edge witness](one-step.md) · [189-edge witness, symmetry and archive coverage](audit/README.md)

## A second record and a longer short return

Three exchanges on the 191-edge parent recover an archived 191-edge snake with a changed longer return and the shorter return still nonterminal. Its 192 vertices pass all 18,336 pair checks. It is archive member 20 in state 73 of the native catalogue. A comparison with a contributor's fixed-facet decisions identifies ten native occupations of exact maximum 191 when all crossings are free. The source, occupancy and minimum-length clauses, archive isometries and log entries were inspected. Those ten contributor decisions have not been independently replayed. [Construction and precise collaborator attribution](control/transfers.md)

If both original pairs of return tips change, 343 occupations are possible from the 191-edge parent. At every length from 192 upwards at least 15 original opposite vertices must be omitted and 16 new ones added. Checked proofs with the opposite facet unrestricted exclude 145 of the 343 placements outright. The others belong to 25 groups with common return tips. [Omission bound](repairs/both-tips.md) · [Exact full-facet coverage and certificates](closure/README.md)

Rebuilding the entire shorter return around the second 191 reveals a unique 13-edge replacement. It fits every one of the 348 longer returns. Seven of these pairings have checked 192-edge exclusions. A 174-edge snake realises another pairing, numbered 21. [Native classification, construction and exact proof scope](lengthening.md)

## Eight-dimensional comparison

The 96-edge donor 17 reaches the eight-cube optimum with its original native occupation and all seven original crossings. Prepending opposite vertices 132 and 133 gives a 98-edge Carlson copy. All 4,851 unordered pairs verify the induced-path condition. A second placement from the preceding round reaches the same length by changing a native return and moving its crossing. [Original crossings, construction and optimality](control/README.md) · [Construction with a changed crossing](../328-rebuilding-a-near-record-double-return/comparison/README.md)

The unrestricted nine-cube interval is unchanged at $191\le a(9)\le230$. The full independent rebuild of the contributor’s upper bound remains open. [Unrestricted theorem and earlier audit](../326-rebuilding-two-connectors/collaborators.md) · [Updated contributor search](collaborators.md) · [Pause and resumption point](PAUSED.md) · [Compiled papers](manuscripts.json)
