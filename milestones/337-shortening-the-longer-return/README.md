# Round 337. A 34-edge return with a different crossing

**The exact maximum over all 128 longer returns with tip 82 is 189 edges.** Each of the two 39-member classes with other tip 26 or 122 attains this maximum. The same holds individually for the four longer returns in the eight archived 189-edge paths. Each additional seven-member class with tip pair 26 and 88 or 88 and 122 is bounded between 187 and 191.

## The 142 native occupations

Keep exactly the marked native arms with tips 42 and 36, and 201 and 133, the unique 13-edge short return in the smaller compartment, and one 34-edge return from the [ordered catalogue](../336-removing-the-native-extension/next/paths-34.json.gz). Site 193 is absent. Both designated returns must cross at both tips. The opposite facet, global endpoints, ordering and orientations are unrestricted. Indices are zero-based. The [rooted count](../331-rebuilding-the-longer-return/audit/census-59.json) gives 34 as the maximum length of a return starting at 82 and 128 paths attaining that length.

| Longer tips | Native choices | Attaining examples for the four individual maxima |
|---|---:|---|
| 26 and 82 | 39 | [1645](../334-rebuilding-all-long-returns/near/witness-189-13-34-archive-245.json), [1652](../334-rebuilding-all-long-returns/near/witness-189-13-34-archive-246.json) |
| 82 and 122 | 39 | [2641](../334-rebuilding-all-long-returns/near/witness-189-13-34-archive-1227.json), [2643](../334-rebuilding-all-long-returns/near/witness-189-13-34-archive-1231.json) |
| 82 with any other partner | 50 | See the [tip count](geometry/README.md) |
| 26 and 88, or 88 and 122 | 14 | See the 187-edge constructions below |

Two checked refutations at threshold 190 cover the four individual placements in the table. Sixteen refutations at 192 cover the other 124 placements with tip 82. Two more at 192 cover the two seven-member groups with tip 88. Additional stronger bounds are recorded by native index in the [audit](geometry/coverage.json). Each group uses a common tip pair. All native alternatives within a group have the same two colour counts. The [model](../332-escaping-the-native-exchange-component/target/model.py) requires an alternative's compulsory tip crossings, forbids its interior mirrors, enforces the global degrees and endpoint count, and imposes the total and both colour thresholds. At least 192 edges require 94 opposite vertices, at least 190 require 92, and both requirements follow from 99 native vertices. These conditions remain necessary at all greater lengths. The decisions impose no agreement with the archived opposite sets or connectors.

Fourteen further refutations at 190 cover all 124 remaining placements with tip 82. Together with the first two decisions at 190, these exclude every length above 189 in the full 128-member family. One group beginning with 2604 timed out initially. The successful rerun covers all nineteen of its placements.

The [solver ledger](results.json) links the native alternatives to checked LRAT receipts. The [published certificates](certificates) were replayed independently in DRUP form against the regenerated formulas, with hashes and addition counts in the [inventory](compact.json). Only checked exclusions count. The independent [coverage calculation](geometry/audit.py) compares the domains and formula dimensions, checks the inherited constructions and verifies distinctness, all vertex pairs and the two designated roles. To repeat the proof checks, increase the offset in steps of ten until the inventory is exhausted.

```powershell
python -B milestones/326-rebuilding-two-connectors/guard.py --folder milestones/337-shortening-the-longer-return bounded publish --replay --offset 0 --count 10
python -B milestones/337-shortening-the-longer-return/geometry/audit.py --complete-all
```

## Moving the crossing from 82 to 88

With 26 or 122 retained, the 279 alternatives at each retained tip whose other tip differs from 82 all use 82 in their interiors. Their opposite occupations must therefore omit 338. For [1673](geometry/other-tip-1673.json) and [2858](geometry/other-tip-2858.json), the new crossing through 88 uses the already occupied mirror 344. At 344 the parent has opposite neighbours 328 and 345, so at least one must be removed. Delete 338, 345 and 349, and insert 343. The resulting two paths each have 187 edges and pass all 17,578 pair checks. For each of the four specified parent and replacement choices, exhaustive completion gives exact maximum 187 with at most three old opposite omissions and arbitrary additions. [Full construction and deletion hypotheses](geometry/README.md) · [Cases](geometry/next-ports.json)

## Next construction and scope

Move the second crossing to 69. [1695](geometry/proposed-1695.json) keeps 26 and [2159](geometry/proposed-2159.json) keeps 122. Each starting path has 179 edges. Interior mirrors 328 and 338 must be removed from the indicated 189-edge parents. The newly required crossing 325 needs one further deletion among its old horizontal neighbours. Rebuild the opposite connectors and both ends without retaining the parent occupation. [Active construction](../../further-research/routes/ACTIVE.md) · [Resumption point](PAUSED.md)

The unrestricted interval remains $191\le a(9)\le230$. The contributor's upper theorem and published audit are unchanged at the reviewed revision. The new local calculations on released facet runs and repaired donor windows have additional hypotheses. [Pinned sources and scope](sources/README.md) · [Manuscripts](manuscripts.json)
