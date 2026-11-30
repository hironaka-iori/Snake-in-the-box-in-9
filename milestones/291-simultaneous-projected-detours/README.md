# Round 291. How many old vertices must a longer snake omit?

**A snake of at least 192 edges shares at most 188 vertices with any cube image of any of the 131 archived 191-edge snakes. For archive shape 191-9 the upper limit is 183 shared vertices.** An archived 191-edge snake has 192 vertices. Thus at least four old vertices must be omitted in every case, and at least nine for 191-9. For a 192-edge candidate these bounds require at least five and ten new vertices respectively. Both endpoints, the order and the number of additions are free. [Archive proof and independent calculation](archive-overlap/README.md) · [Nine-omission certificate](full-cube/sparse/indices-e3b0c44298fc1c149afbf4c8-loss-8-target-192.json)

## Simultaneous changes to projected gaps

Begin with the 191-edge witness from [Round 290](../290-releasing-a-projected-site/README.md), an image of 191-9. Keep both projected endpoints and either every even-indexed or every odd-indexed site in order. Each of its 81 gaps may independently keep its original length or gain two steps. Neither choice of parity permits any lift using even one of the lengthened gaps. This includes simultaneous changes in any number of gaps, with all intervening projected sites and crossings free. The changed 97-edge and Carlson 98-edge controls also exclude every nonempty choice of lengthened gaps. Their respective families, including the unchanged gaps, have exact maxima 97 and 98. [Counts and decisions](summary.json)

For each gap enumerate all simple local routes of the permitted lengths. The route interiors must avoid every anchor and must be pairwise disjoint. A selected site has an entry face and an exit face. A difference gives one crossing. An edge used in the projected path joins the exit face to the next entry face and cannot join two doubled sites. A neighbouring pair unused as a path edge must be single and on opposite faces if both sites are selected. These conditions give an exact lift by the [ordered projection theorem](../286-all-crossings-of-a-projected-interval/README.md). Relative to the original projected edge count, each lengthened gap contributes two additional edges and each crossing contributes one. [Route enumeration and proof calculation](detours.py) · [Reconstructed formula inventory](inventory.py)

## Releasing the order and choosing actual cube vertices

Write \(b_i\) for the first actual full-cube vertex visited at projected index \(i\) in the 161-edge projection of the 191-9 example. Take either of the following two sets of indices, then add indices 0 and 161. The last index gives vertex 318, immediately before the final crossing to 314.

| Required indices before adding 0 and 161 | Actual vertices required | Greatest snake length |
|---|---:|---:|
| Even indices except those congruent to 4 modulo 12 | 68 | 191 |
| Odd indices except those congruent to 5 modulo 12 | 69 | 191 |

Any full-cube snake containing all the indicated \(b_i\) is covered, in any order and with either endpoint anywhere. The saved 191-edge snake attains both upper bounds. Removing the order here fixes the actual face of each listed vertex. The simultaneous-gap calculation above allows the faces to vary. Each 191 ceiling was certified directly by requiring the degrees of an induced path and at least 193 selected vertices. The displayed cases, including the separate bound permitting any eight omitted old vertices, were infeasible even before enforcing connectivity. [68 actual vertices](full-cube/sparse/indices-4c19b30ae0da87d1eef13962-loss-all-target-192.json) · [69 actual vertices](full-cube/sparse/indices-3256e140a7c593f728872ea0-loss-all-target-192.json) · [Full-cube formulation and cycle cuts](full-cube/README.md)

The attempts retaining each third or fourth projected index, and two other choices of 62 actual vertices, reached their time limits. The original 191-edge witness still supplies their lower bound. [Open cases and certified exclusions](summary.json)

## Comparison across the archive

For each donor, choose up to three of its 192 vertices to omit. A single outside vertex can enter only if it touches at most two surviving vertices and each old vertex it touches still has room for an incident edge. The calculation screened all 154,554,979 donor–deletion choices and considered all admissible sets of additions. A second calculation used full-cube vertex selection. All 131 resulting exclusions have independently replayed certificates. The complete archive conclusion holds after any cube symmetry. [Enumeration totals](archive-overlap/summary.json) · [Per-donor certificates](archive-overlap/certificates)

The bound of nine omissions for 191-9 also applies to its cube images. If an archived path omits \(d\) vertices of an aligned copy of 191-9, every longer snake must omit at least \(9-d\) of its vertices. This gives the following cumulative counts.

| Guaranteed minimum number omitted by a longer snake | Archive shapes covered |
|---:|---:|
| 4 | 131 |
| 5 | 41 |
| 6 | 17 |
| 7 | 9 |
| 8 | 3 |
| 9 | 1 |

All alignments with \(d\leq8\) were covered. Deleting at most eight vertices splits the original path into at most nine runs, with at least 184 surviving vertices. One run has at least 21 vertices and occurs consecutively in both induced paths. Matching every 20-edge window in both orientations recovers its partial coordinate map. Enumerating the unused coordinate images and fixing the translation at its first vertex covers every possible alignment in this distance range. The upper bounds on overlap follow by counting omitted vertices; equality of those bounds for a longer snake remains open. [Aligning isometries](archive-overlap/transfer.json) · [Alignment calculation](archive-overlap/transfer.py)

The global range remains \(191\leq a(9)\leq230\). [Contributor's theorem and audit](contributor.json) · [Manuscript build records](manuscripts.json) · [Continuing construction route](../../further-research/routes/ACTIVE.md)
