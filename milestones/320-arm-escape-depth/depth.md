# Complete endpoint and arm closures down to 180 edges

Starting from all 1,042 archived 190-edge snakes and all 131 archived 191-edge snakes, any sequence of the following operations that produces a different snake of at least 190 edges must at some time have **at most 179 edges**. Two snakes are considered the same if they differ by a cube isometry or reversal.

1. Delete one endpoint or append one adjacent vertex at either endpoint, preserving inducedness.
2. Fix an interior vertex of the current path and, on one side of it, exchange two coordinate directions relative to that fixed vertex. Retain the result if it induces a path.

This also applies to any such sequence reaching 192 edges. Existence of a successful sequence from length 179 remains open. A multi-site replacement made in a single step is covered only if it can be expressed by the stated moves with the required intermediate lengths. [Complete move definition and rotation proof](../319-regrowing-reconstructed-arms/README.md)

| Minimum length throughout the sequence | Distinct reachable shapes | At 189 edges | At 190 edges | At 191 edges |
|---|---:|---:|---:|---:|
| 184 | 46,129 | 2,234 | 1,042 | 131 |
| 183 | 102,113 | 2,294 | 1,042 | 131 |
| 182 | 155,308 | 2,355 | 1,042 | 131 |
| 181 | 522,072 | 2,728 | 1,042 | 131 |
| 180 | 801,464 | 2,767 | 1,042 | 131 |

All five rows are complete and none contains a path of length 192. At each floor the paths of lengths 190 and 191 were compared by their canonical transition words with the complete starting catalogue. The paths of these lengths are exactly the original shapes. The individual 180-edge and 181-edge rows of the last closure contain 211,706 and 186,996 shapes, respectively. [183-edge floor](bank-floor183-limit140000.json) · [182-edge floor](bank-floor182-limit200000.json) · [181-edge floor](bank-floor181-incremental-resume900000.json) · [180-edge floor](bank-floor180-incremental.json)

## Lowering the floor

The two initial enumerations repeated the Round 319 traversal from all starting shapes at the specified floor. Suppose the full component reachable at floor $f+1$ is known. At floor $f$, any move from this known set to a previously unseen vertex must first delete an end from a path of length $f+1$. Every other move would already have been legal at the higher floor. Seed both such deletions wherever applicable, then traverse every legal move of every newly reached shape. This proves the incremental enumeration includes every newly reachable shape. After selecting the first cuts, states at all lengths above the new floor are eligible. [Implementation](Boundary.cs) · [Driver](lower.py)

To check a candidate arm exchange, the implementation precomputes at each cube vertex the earliest chronology index in its closed neighbourhood. It then applies the cut-interval criterion from Round 319 with one such lookup per candidate suffix site. The visited-state table packs four canonical transition directions in each 16-bit character and stores the word length explicitly. At floor 181 an initial run stopped when the state table contained 480,000 entries. Its resumed run read every saved state in its old order and restarted at the last partly traversed state, including that state itself. The resumed enumeration ended after all 522,072 entries were fully visited. The floor-180 extension then began from that finished set.

[The move certificates for 181](bank-floor181-incremental-resume900000.moves.gz) and [for 180](bank-floor180-incremental.moves.gz) record every seed word directly and every later path by its parent index and move. They can be decoded without the original native search. On an endpoint operation, insert or remove the matching outer transition. On a pivot, interchange the two named letters throughout the suffix, then renormalise coordinate labels and orientation. A second implementation replayed each parent move and compared the SHA-256 digest of every canonical word, in discovery order, to the original traversal. This checks the attained paths. The complete expansion of each path in the native search supplies the exclusion. [Encoder and independent replay](moves.py) · [181-edge floor digest](bank-floor181-incremental-resume900000.digest.json) · [180-edge floor digest](bank-floor180-incremental.digest.json)
