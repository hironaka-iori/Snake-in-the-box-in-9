# Exchange components of the 858 longest native returns

Keep the 12-edge and 35-edge marked native arms and the unique 13-edge short return in their labelled Round 331 placements. **The 858 possible 35-edge longer returns fall into 15 components under single-site exchanges, with 1,862 exchange edges.** Each exchange deletes one native vertex and adds one, leaving the other 35 vertices of that return fixed. Both results must be induced paths in the 59-site compartment. Paths differing only by reversal have the same support. This classification concerns the native facet, before choosing opposite-facet connectors. [Full list of ordered paths](../maximum-59.json.gz) · [Component members, tips and old representatives](classification.json.gz)

The 348 longer returns from Round 329 are exactly the component whose smallest Round 331 index is 0. The other 510 are new choices for this construction. Of those, 194 differ from their closest old support in two replacements, 196 in three, 84 in four, and 36 in five. These counts measure the difference of the supports directly. There is no sequence of single-site exchanges between the old component and any of the other fourteen components while the 35-edge length is maintained.

The table uses zero-based indices in the ordered Round 331 catalogue. Each suggested member minimises, in order, the number of archive opposite sites opposite a new native interior, the number of required return crossings absent from the archive, the number of native substitutions relative to the archived longer return, and the index. The archive is the aligned 191-edge path numbered 18, with the additional site 42. The last two columns give immediate necessary opposite-facet edits. They do not account for other far contacts or connector order. [Aligned archive path](../../330-lengthening-two-returns/sources/return-witness-191-18.json)

| Smallest index | Members | Exchange edges | Minimum replacements from any old support | Suggested member | Forced opposite omissions | Missing return crossings |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 348 | 706 | 0 | 392 | 0 | 0 |
| 14 | 228 | 549 | 2 | 378 | 1 | 0 |
| 97 | 10 | 13 | 2 | 97 | 3 | 0 |
| 107 | 228 | 549 | 2 | 552 | 4 | 0 |
| 110 | 1 | 0 | 5 | 110 | 5 | 1 |
| 115 | 10 | 13 | 2 | 383 | 1 | 0 |
| 159 | 4 | 4 | 2 | 376 | 1 | 1 |
| 180 | 1 | 0 | 5 | 180 | 6 | 2 |
| 181 | 6 | 7 | 4 | 186 | 4 | 1 |
| 187 | 4 | 4 | 2 | 188 | 5 | 2 |
| 356 | 6 | 7 | 4 | 410 | 2 | 1 |
| 412 | 4 | 4 | 2 | 415 | 4 | 2 |
| 577 | 2 | 1 | 5 | 578 | 4 | 2 |
| 579 | 2 | 1 | 5 | 580 | 3 | 2 |
| 689 | 4 | 4 | 2 | 690 | 2 | 2 |

The aligned archive uses Round 331 index 392, corresponding to Round 329 representative 0. Member 378 keeps its two longer-return tips, 26 and 75, and forces the omission of opposite vertex 372. Member 383 has tips 26 and 116, both already represented in the opposite facet, and forces the omission of opposite vertex 344. These two placements belong to different components.

## Proof of the exchange and symmetry classification

Associate a vertex to each of the 858 supports in the complete native census. Two different supports share a 35-site subset exactly when they differ by one exchange. Store every set obtained by deleting one of the 36 sites from each support, and join all pairs that yield the same set. Breadth-first traversal gives the table. An independent check examines every unordered pair of supports and compares the resulting edge with whether their symmetric difference contains two sites. Reconstructing the old supports from the saved parent and edit of every Round 329 state identifies all 348 with the first component. [Native census](../census.json) · [Classification and pairwise verification](classify.py)

No two different supports are equivalent under a native cube isometry fixing the marked 35-edge arm as a vertex set. This arm is an induced path, so its order must be preserved or reversed. Number coordinates from 0 to 7. Reading from 201 to 133, the first and sixth transitions both flip coordinate 4. Reading in reverse, those transitions flip coordinates 3 and 2. Thus no coordinate permutation realises reversal. Preserving the order fixes the seven used coordinates 0 through 6 individually and therefore also fixes coordinate 7. Fixing the first vertex makes the translation zero. The only coordinate map is the identity, including when the other two marked components must also be preserved.

## All extensions at the ends of the marked arms

Keep one of the 858 longer returns and the 13-edge shorter return exact. Extend either end of either of the other two native arms by any number of successive vertices, retaining the induced paths and keeping the four components mutually nonadjacent. The four rows below are exhaustive.

| Extension at the 12-edge arm | Extension at the marked 35-edge arm | Compatible longer returns |
| --- | --- | ---: |
| None | None | 858 |
| Append 42 at tip 34 | None | 858 |
| None | Append 193 at tip 201 | 24 |
| Append 42 at tip 34 | Append 193 at tip 201 | 24 |

For each placement and each current tip, a new vertex can be appended precisely when it is unoccupied and that tip is its only occupied native neighbour. Exhausting this rule from every start gives the four rows. Adding 42 changes neither native compartment. Adding 193 removes only site 65 from the 59-site compartment and no site from the 18-site compartment. The compatible 24 longer returns comprise six whole exchange components, with smallest indices 181, 187, 356, 577, 579 and 689. All are outside the earlier 348. The archive's long placement 392 contains 65, so it admits only the extension by 42. Feasibility with the opposite facet fixed or rebuilt is a separate question. [Exact placements and compartment sites](classification.json.gz)
