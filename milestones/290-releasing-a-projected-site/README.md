# Round 290. Releasing one retained projected site

The changed 191-edge example from Round 288 is a reversed cube image of archive path **191-9**. Its projection on coordinate 2 has 161 edges. Keep its two endpoints and every second site, then release any one interior retained site. Every site between retained sites and every crossing is free. With all gap lengths unchanged, the exact maximum is **191**. Lengthening the gap around the released site by two projected steps gives no lift. Shortening it by two gives exactly two feasible releases. [Vertex sequence and input projections](seeds.json) · [Counts and explicit cube isometry](summary.json)

| Change to the merged gap | Choices of parity and release | Choices admitting a lift | Greatest full-cube length |
|---|---:|---:|---:|
| Original length | 160 | 160 | 191 |
| Two extra steps | 160 | 0 | No lift |
| Two fewer steps | 160 | 2 | 189 |

The shortened cases both retain the odd-indexed sites apart from the release. Releasing index 25 permits exactly 187 edges at best. Releasing index 55 permits exactly 189. Each maximum has a checked path and an exclusion of the next length. The negative result at the length of the projection itself rules out every lift in the other 158 cases. At the original length the saved path is a witness for every release. [Two exact optima](shortened-optima.json) · [Shortened-gap decisions](9--2-any.jsonl) · [Lengthened-gap decisions](9-+2-any.jsonl)

In eight dimensions, the changed 97-edge lift of donor 96-16 on coordinate 3 has 84 projected edges. None of its 83 releases reaches 98 at any of the three gap lengths, so the union has exact maximum 97. The saved Carlson 98-edge path was projected on coordinate 4, the least-indexed coordinate having the most crossings. Its projection has 72 edges. Each of its 71 releases retains a 98-edge example at the original length and excludes 99. Changing the gap length by two in either direction excludes 98 throughout this control. [Lower-dimensional seeds](seeds.json) · [Decision counts](summary.json)

For each parity and each release, only the prescribed gap length changes. Shifting subsequent indices by the same amount preserves the order of all other retained sites. The [fixed-site lift criterion](../288-alternating-projected-sites/README.md) is exact for each resulting list. Exclusions have independently replayed LRAT proofs. Matching ZIP and JSONL filenames hold each certificate archive and its decisions. The inventory checks their digests and the actual geometry of the saved paths. All 697 changed 191-edge examples saved in the Round 288 queries for a changed projected order correspond to 93 of the 131 archive shapes under cube isometry and reversal. [Enumeration](release.py) · [Refinement of shortened cases](shorter.py) · [Evidence inventory](inventory.py)

The two length changes were confined to one gap. Round 291 allows many gaps to change together and also studies individual full-cube vertices with their order free.
