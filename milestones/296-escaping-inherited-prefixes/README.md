# Round 296. Reducing the two one-vertex bridges to one

At placement 88 of the marked nine-dimensional snake, keep the same two ordered runs of 72 and eight vertices. Their joining endpoints are 49 and 304. They can meet through 48 or 305, giving two 81-vertex middles. A completion preserves this middle and may extend its two free ends by arbitrary induced tails.

**Bridge reduction theorem.** For each length $L\ge191$, replacing 305 by 48 gives a bijection from all labelled $L$-edge completions through 305 to the $L$-edge completions through 48 whose tails omit 273, 289, 307 and 309. The map preserves both ordered tails. Thus to find a snake of at least 192 edges with either middle, it suffices to search the middle through 48. Among the 128 shortest middles left open in Round 295, 127 now suffice for that existence question. The existence of a 191-edge completion with either of these particular middles remains open. [Round 295 catalogue](../295-short-connectors/remaining.json) · [Independent certificate audit](switch-certificate-audit.json)

## Proof

For any fixed snake through 305, the switch preserves the two edges at the join. A new chord could only join 48 to a retained vertex. Enumerating the nine neighbours of 48 leaves just one possible tail vertex, 56. Of the nine neighbours of 56, only 40 and 58 are compatible with the middle. The reverse calculation gives the four possible tail vertices adjacent to 305. Consequently a switch from 305 succeeds exactly when 56 is absent. A switch from 48 succeeds exactly when the four listed vertices are absent. These geometric statements hold at every length. The same calculation has an explicit 185-edge example that switches in both directions. [Geometry, local witnesses and both 185-edge sequences](switch-geometry.json) · [Verifier](switch_audit.py)

It remains to exclude a path of at least 191 edges containing 56 and the 305 middle. The table partitions paths by their actual neighbours at 56. Each row allows arbitrary changes to the rest of both tails.

| Neighbours of 56 on the path | Cases needed to exclude 191 or more edges |
|---|---|
| 58 alone | One certificate with 56 as the endpoint next to 58. |
| 40 alone | From 40, stopping closes an isolated two-vertex path. The next vertex can only be 8, 41, 42 or 296. For the branch through 8, stopping closes an isolated three-vertex path. The onward choices are 0, 12 and 264. All remaining cases have certificates. |
| Both 40 and 58 | From 40, stopping or taking 8, 41, 42 or 296 exhausts the possibilities. Choosing 42 makes the four-cycle on 40, 42, 56 and 58. After choosing 8, the path stops there or continues to 0, 12 or 264. Every case other than the four-cycle has a certificate at the necessary stage of this partition. |

The decision imposes a lower bound on the total number of selected vertices. This directly covers every length above the threshold, including cases where shortening a path could discard vertex 56. The verifier reconstructed the possible vertices and the case covers, enumerated subsets in each four-dimensional face to check the local bounds, then replayed the LRAT certificates. The resulting bound for the exceptional family containing 56 is at most 190 edges. [Cases at 56](switch-cases.jsonl) · [Cases at 40](switch-step40.jsonl) · [Cases at 8](switch-step8.jsonl) · [Verifier](switch_case_audit.py)

## What the constructions attain

| Construction | Through 48 | Through 305 |
|---|---:|---:|
| Longest explicit example retained in this round | 190 | 185 |
| Avoids all tested forbidden patterns for length 191 | 182 | 177 |
| Avoids all tested forbidden patterns for length 192 | 181 | 177 |

The 181-edge and 177-edge examples also depart on both sides from **every** eight-vertex prefix in the aligned donor catalogue. Their longest agreements, counting from the middle, are one and seven vertices for the first example, and three and seven for the second. The 182-edge example through 48 avoids the tested 191-level obstructions. It contains one of the obstructions at 192, distributed over three vertices of its left tail and seven of its right. Any reconstruction preserving the middle and reaching 192 must change at least one of those ten vertices. The entries are achieved lengths. [181- and 177-edge paths](rebuild-targeted.json) · [182-edge path](rebuild-gaps.json) · [Prefix comparisons](witness-prefixes.json) · [Pattern certificates](pattern-audit.json)

Round 295 had excluded 148 of the 192 shapes obtained by fixing the first eight vertices of one tail from an aligned donor. Round 296 excluded a further 38. Of the six that remain open, four use 48 and two use 305. Tails that differ from every archived prefix lie outside this count. In the fixed alignment to the 190-edge donor 190-153, any completion of at least 191 edges must omit at least 13 donor vertices through 48, or 17 through 305. [Prefix and omission audit](audit.json) · [Endpoint partition audit](prefix-branch-audit.json)

## Further evidence

- The anchored two-coordinate lifting criterion decides whether a prescribed walk in the quotient cube lifts to a snake. It gives the number of ordered lifts by solving parity constraints. Three 96-edge donor shapes in eight dimensions occur as the three consecutive windows of the known 98-edge example. Pinning each window determines the lift of its two-step extension uniquely for all 28 coordinate pairs. [Lifting criterion and relation to Round 205](fold-proof.md) · [Eight-dimensional comparison](runs/fold_audit-20261201T140642810162Z.log)
- Extending the labelled 190-edge donor produced a 192-edge walk with a single chord. Its vertex set contains a longest snake of exactly 190 edges. An exhaustive examination of 18,296,527 ordered pairs of the specified arm moves found no two-move repair. [Explicit walk, longest contained path and exact counts](repair-walk-diagnostic.json)
- The [run records](runs/) also cover searches that reattached distal arm sections, moved those sections by cube symmetries, extended projected walks and replaced interior segments. A time limit contributes no exclusion. The [manuscript records](manuscripts.json) identify the two updated papers.

The reviewed global bounds remain $191\le a(9)\le230$. The lower bound has an explicit witness. The contributor's upper-bound theorem has a saved passing audit. A fresh independent build of its full dependency chain is outstanding. [191-edge witness](../../outputs/snake9_witness.json) · [Contributor status](../292-rebuilding-a-free-block/contributor.json) · [Marked route](../../further-research/routes/ACTIVE.md)
