# Round 289. Lengthening one gap in the projected order

**The axis-zero projection of donor 190-537 admits no lift when any one gap between consecutive retained sites is lengthened by two or four steps**, with the endpoints and either alternating set of projected sites retained in order. The unmodified projection admits a 191-edge lift. The 308 exclusions apply even if no crossing is required. [Complete counts](summary.json)

Write the 154 original projected sites as \(q_0,\ldots,q_{153}\). For each parity keep the 77 sites of that parity and the endpoint of the other parity. These 78 retained sites determine 77 consecutive gaps. Pick one gap of original length \(d\) and replace it by an arbitrary walk of \(d+2\) or \(d+4\) steps with the same endpoints. Every other gap keeps its original length. The intermediate sites in *all* gaps and every crossing may be chosen afresh. The complete projected path must have distinct sites because it comes from an induced path. A change in gap length shifts the indices of all subsequent anchors. [Family definition and calculation](gap.py)

| Extra projected edges | Resulting projected length | Choices of parity and gap | Cases admitting any lift |
|---:|---:|---:|---:|
| 2 | 155 | 154 | 0 |
| 4 | 157 | 154 | 0 |

For each free index the candidate sites are those within the available distances and of the correct parity from both bounding anchors. Reusing a fixed anchor at another index is forbidden. The [Round 288 encoding](../288-alternating-projected-sites/README.md) enforces distinctness, successive adjacency and all conditions for a lift. There are two independent thresholds in the saved decisions. First, length at least 192 was excluded in each of the 308 cases. Second, the smaller threshold was set equal to the projected length. Every lift would attain this smaller threshold because each crossing adds one edge. Its exclusion proves that the detoured projected order cannot lift at all. Each exclusion has a replayed proof, and the inventory matches the saved proof digests to the decisions. [Minimum-length calculation](capacity.py) · [Evidence inventory](summary.py)

| Evidence | Two extra steps | Four extra steps |
|---|---|---|
| Decisions at the projected length | [155 edges](capacity-2.jsonl) | [157 edges](capacity-4.jsonl) |
| Certificates at the projected length | [Proofs](capacity-2-proofs.zip) | [Proofs](capacity-4-proofs.zip) |
| Decisions at 192 | [Decisions](extra-2-target-192.jsonl) | [Decisions](extra-4-target-192.jsonl) |
| Certificates at 192 | [Proofs](extra-2-proofs.zip) | [Proofs](extra-4-proofs.zip) |

The obstruction concerns one donor, one coordinate and one changed gap. It leaves open changes to retained sites, detours in several gaps, and other projections. The comparison donor 190-156 on coordinate 2 already admits a changed order at 191 in [Round 288](../288-alternating-projected-sites/README.md). The continuing [construction route](../../further-research/routes/ACTIVE.md) records that distinction. The [contributor review](contributor.json) and [manuscript build records](manuscripts.json) accompany this checkpoint.
