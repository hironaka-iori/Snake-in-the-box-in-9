# Round 335. Changing the shorter return

**Shortening the native return from 13 edges to 12 increases the exact maximum from 187 to 188 at each of 378, 408, 563 and 565. Only short return 10 attains 188 in any of these four placements.** More generally the exact maximum over the 418 placements with longer-return tip 75 is 191.

## Scope and constructions

Keep exactly four native components. Two are the prescribed arms with tips 42 and 36, and 201 and 133. Site 193 is absent. Choose one of the eleven 12-edge short returns and one of the 38 length-35 longer returns having tip 75. Both designated returns must cross to the opposite facet at each tip. All opposite vertices, the global ends, the traversal order and orientations are free. Indices start at zero. Orient the short paths from their smaller tip and sort lexicographically. Use the existing [catalogue of longer returns](../331-rebuilding-the-longer-return/maximum-59.json.gz).

| Longer return | Upper bound for short 0, 8, 9 | Upper bound for short 1 through 7 | Exact maximum for short 10 |
|---|---:|---:|---:|
| 378 | 187 | 187 | [188](../334-rebuilding-all-long-returns/near/witness-188-12-35-archive-3096.json) |
| 408 | 187 | 187 | [188](../334-rebuilding-all-long-returns/near/exchanged-188-long408-258b64d728f1.json) |
| 563 | 187 | 186 | [188](witness-188-4709be5e3fd3.json) |
| 565 | 187 | 186 | [188](witness-188-009cd0916ad8.json) |

An extra necessary condition follows. Every one of these 188-edge snakes contains opposite vertex **427**. Short return 10 has the same tips as 8. If 427 were absent, replacing the native segment $(187,185,169)$ by $(187,171,169)$ would keep the opposite occupation unchanged. The only new possible opposite neighbour is $171+256=427$. This would give a forbidden 188-edge path with short return 8.

The two new constructions in the last two rows start at 133, follow the native arm to 201, use a 44-edge opposite connector from 457 to 436 and traverse short return 10 from 180 to 178. They differ in which native run follows.

* At 563, connect 434 to 292 by 18 opposite edges, traverse 36 to 42, then use 298, 362, 378 to reach native 122. Follow the longer return to 75 and finish with a 22-edge opposite tail from 331 to 328.
* At 565, connect 434 to 378 by 19 opposite edges and traverse 122 to 75. The 22-edge opposite interval from 331 to 292 now connects to the native arm from 36 to 42. Finish at 298, 302.

For either construction one can use exactly four of the nine longer returns with tips 75 and 122 while retaining every opposite vertex. The four are 563, 565, 569 and 576. Opposite site 359 prevents 562, 564, 568 and 574 because its native mirror would be interior. Site 372 prevents 575. The [eight ordered constructions](transfers.json) pass all 17,766 pair checks apiece. For each transition word rename its directions by order of first occurrence and take the lesser of the forward and reversed words. This removes translations, coordinate permutations and direction of traversal. The eight resulting words are distinct and none occurs in the 6,558-entry length-188 collection from Round 300. [Exchanges and archive comparison](transfers.py) · [Separate check of vertex pairs and placements](comparison/witness-verification.json)

## Proof of the bounds

For the larger family, short 10 with longer return 339, 392, 568 or 569 attains 191. The [reconstruction from archived sources](geometry/README.md) gives a checked representative for each in [ordered form](geometry/local.json.gz). It also gives exact compatibility rules for 840 choices of tip pairs representing all $11\cdot858=9,438$ native placements. Only the 418 placements with longer tip 75 are covered by the new free-opposite bound.

The [decisions](results.json) use the [opposite-facet model](../332-escaping-the-native-exchange-component/target/model.py) with the roles of the two designated returns interchanged. For each fixed longer-tip pair, group the possible short paths by tip parity. The native occupation has 99 vertices, with one colour occurring 50 times and the other 49. Each alternative selects its available opposite sites and requires both short and both long crossings. At least 192 edges require at least 94 opposite sites and at least 96 vertices of each colour across both facets. The same necessary total and parity inequalities at the lower thresholds cover every greater length. Disconnected solutions can only weaken the exclusion unless cut by a justified cycle clause. No global endpoint or archive agreement is required. [Grouping and search](families.py) · [Formula sizes, coverage and bounds by placement](inventory.json)

1. Eight refutations exclude 189 edges and above for the four starting longer placements and all eleven short returns.
2. Twenty refutations exclude 192 edges and above for the remaining 374 placements. Each of the ten longer-tip pairs gives two parity groups.
3. Eight more exclude 188 edges and above for short 0 through 9 at each of the four starting placements. Two further refutations exclude 187 edges and above for short 1 through 7 at 563 and 565.

Every exclusion has a checked LRAT receipt and a [published compact proof](certificates) independently replayed against the exact regenerated formula. Four preliminary decisions without archived proofs contribute no exclusion. The [inventory](compact.json) links both proof formats. For replay, increase the offset in batches of ten up to 30.

```powershell
python -B milestones/326-rebuilding-two-connectors/guard.py --folder milestones/335-changing-the-short-return bounded refutations --replay --offset 0 --count 10
python -B milestones/335-changing-the-short-return/inventory.py --complete
python -B milestones/335-changing-the-short-return/comparison/verify.py
```

## Lower-dimensional explanation and next construction

In the seven-cube, removing the native tip 25 from the unique four-edge return through 29, 21, 53 and 49 moves a compulsory crossing to 29. This increases the exact maximum from 49 to 50. Trimming 49 instead cannot give 50. In the six-cube, four of fourteen one-edge-shorter choices improve the best length from 24 to 26. These examples distinguish the gain from a particular change of crossing from the effect of the shorter length alone. [Proofs, complete small cases and ordered paths](comparison/README.md)

The unrestricted interval remains $191\le a(9)\le230$. The next construction restores the maximum returns and releases 42, allowing the first native arm to stop at 34. The [square reduction](../334-rebuilding-all-long-returns/geometry/extra.md) requires opposite 290 to be internal and 298 absent in an improving path. The alternative shortens the longer return to 34 edges, starting with the [eight ordered 189-edge paths](../334-rebuilding-all-long-returns/near/README.md). [Manuscripts](manuscripts.json) · [Active route](../../further-research/routes/ACTIVE.md)
