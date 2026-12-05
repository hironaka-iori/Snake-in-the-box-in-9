# Q9 overnight donor search

Upstream anchor: 942860fce10bffc6aa14c3b8e49d8d2e46e01461, Round 322. The branch is a standalone research supplement, not a modification of the manuscripts or their headline bounds.

The priority queue independently encodes the final 91-edge donor 59 branch (12 cases at 192 edges and 14 longer minimum spans) in DIMACS CNF. It includes four shorter positive controls. The wider queue tests 192 edges for single nonterminal returns, with precisely two native runs and no additional native visits, across other 91-edge windows of donors 30, 49, 59, 69, 73 and the final 90 edges of donor 59. Any longer native run containing one of the already excluded 92-edge shapes is skipped by inheritance. An UNSAT result in the wider queue does not exclude other crossing patterns, longer minimum spans, or Q9 generally.

Run `python make_queue.py` to regenerate the wider queue from the pinned published donor paths. Place Kissat at `tools/kissat/build/kissat` and DRAT-trim at `tools/drat-trim/drat-trim`. Example: `python overnight.py priority.json <UTC-deadline-as-Unix-seconds> 160 runs 5`. The program keeps cases distinct by labelled geometry and endpoint parity, and verifies every proposed witness against all vertex pairs. Certificates are checked with a separate DRAT verifier; timeouts and UNSAT without a replay are separate statuses. The compressed reproducible native CNF/DRAT pairs are written locally alongside their uncompressed SHA-256 digests. Files are never changed in the upstream checkout.

## Longer minimum spans for the wider windows

Regenerate the exact-192 queue first, then run `python make_longer_queue.py`. The longer queue covers the same 95 labelled main-run/return pairs (30 windows), not additional return geometries. For a candidate with exactly two native runs and a nonterminal return, take the interval of the path from the far end of the main native run, through the connecting opposite-facet bridge and through the entire native return, to the first opposite vertex after the return. The minimum length of this interval is

`len(main_run) + len(return_run) + 1 + bridge_edges`,

where the two lengths on the right count vertices and there are three vertical edges. The bridge is induced in Q8, so it has at most 98 edges. If the minimum span is at most 192 and the original snake has at least 192 edges, extend the interval within that original path to exactly 192; the two native runs and both return crossings stay intact. Otherwise crop to the minimum span itself. This makes the far main endpoint a native endpoint and the first opposite vertex after the return the forced opposite endpoint. Enumerate both orientations of each native run and retain endpoint colours consistent with the span parity. A span proof does not require explicitly constraining the internal bridge length: a solution to a minimum-span case with a chosen orientation and the stated endpoints would have that length, and the encoding can even overapproximate the required topology without invalidating UNSAT.

This adds 460 labelled cases: 186 at span 193, 190 at 194, 70 at 195 and 14 at 196. Report only independently checked results; unrun, timed out and unreplayed cases remain open. Once both queues are closed, this argument excludes all lengths at least 192 for these geometries, but not a terminal return, extra native visits, excluded window shapes without their upstream proof, or Q9 as a whole.

## Saved run results

Snapshot time: `2026-12-05T20:29:38.552651+00:00` (UTC). Counts below concern labelled cases, not symmetry classes.

| Queue | Labelled cases | Independently replayed exclusions | Verified witnesses | Unresolved |
| --- | ---: | ---: | ---: | ---: |
| Donor 59 final 91-edge window and short controls | 30 | 26 | 4 | 0 |
| Wider, exactly 192 edges | 380 | 380 | 0 | 0 |
| Wider, minimum span 193–196 edges | 460 | 460 | 0 | 0 |

The wider exact-length and minimum-span queues are both complete. The cropping argument therefore excludes lengths at least 192 for the enumerated nonterminal single-return families. The final 91-edge donor 59 geometry is covered separately in the priority queue. This does not exclude other crossing patterns.

No witness of 192 or more edges was found. The short controls are 114-edge paths and do not change the Q9 bounds.

The CSV lists every scheduled case, including uncompleted cases. The JSON snapshot contains full witness sequences and CNF/DRAT SHA-256 receipts for independently replayed exclusions. Raw proof traces and solver binaries are not committed. To reproduce the proofs, use [Kissat 4.0.4](https://github.com/arminbiere/kissat/tree/8af8e56f174b778aef3aa45af9f739b2a5f492c2) and [DRAT-trim](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985), run the queues, and check that the verifier prints `s VERIFIED`. Cycle cuts used by any case are recorded in `cycle-cuts.json`. A selected cycle has all induced degrees two inside the cycle, so a connected induced path cannot contain it; the clause forbidding selection of that whole cycle is sound. Use `python replay_case.py LABEL --proof FILE` to regenerate a checked instance and verify its supplied proof against the recorded hashes. Runtime and proof bytes are solver-build dependent. This supplement is not a proof of an unrestricted bound.
