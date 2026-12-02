# The exact longest projection that leaves the previous family

**The greatest length of a projection onto six coordinates that can be retained when leaving the 3,752-shape Round 306 family in a single move is 167 edges. Exactly two outside 189-edge shapes attain it.** This statement concerns 189-edge source and target paths in the nine-cube. Reversal, coordinate permutation and translation are allowed. A move keeps the ordered projected positions, chooses the three omitted coordinates freely and grows both outer ends.

The Round 306 family is closed at 168. If an outside path could keep an interval of length at least 168, its first 168 projected edges would suffice to reconstruct it in the earlier census. The two explicit paths below give the matching lower bound. The independent enumeration checked every placement of every 167-edge interval in the original family, then every placement in the two additions. These were the only two additions even under repeated moves. Its exact maximum at lengths 189 and above is 191. The final family has 3,754 shapes at 189, 1,042 at 190 and 131 at 191. [Original closure](../../306-joining-interior-segments/closure/README.md) · [167-edge closure and witnesses](167/closure.json) · [Verification and totals](167/verification.json)

## A construction changing one retained step

Take source 3186 of the old catalogue, from row 627 of the Round 300 closure witness ledger. Relabel coordinates by $0\mapsto5$, $3\mapsto0$, $5\mapsto3$, fixing the other six coordinates. Translate the result by exclusive-or with 9. Starting at vertex 9, keep the first 165 donor edges literally, change transition 166 from coordinate 0 to coordinate 3, and keep transition 167 on coordinate 5. The new core has exactly the same projection on the seven coordinates other than 0 and 3. Its full 167-edge transition sequence differs from the source sequence even up to cube symmetry and reversal. Coordinates have indices 0 through 8; edge positions begin at 1.

From this core, append either of the following transition sequences of 22 edges.

```text
4 0 5 2 3 5 0 4 1 5 0 2 5 4 0 5 3 2 5 0 4 1
4 0 5 2 3 5 0 4 1 5 0 3 5 4 0 5 2 3 5 0 4 1
```

The resulting snakes share their first 178 edges. On the final 11 edges, swapping coordinates 2 and 3 about their common vertex 178 maps the first suffix to the second. The full paths are inequivalent under cube isometry and reversal. Each has 190 distinct vertices, consecutive pairs at distance one and no other adjacent pair. [Donor, both full vertex sequences and coordinate map](167/construction.json) · [Direct transition and path verification](construction.py)

The construction keeps **seven** coordinates at all 168 positions of the retained 167-edge core. Any move retaining seven coordinates is included in the six-coordinate census. Thus from the same 3,752 sources the same two paths, and only those two, are reachable outside the family by retaining at least 167 edges on seven coordinates. Repeated seven-coordinate moves add no further paths at length 189 or above. This sharper assertion uses the displayed literal construction and inclusion in the exhausted six-coordinate class.

## How much does changing one coordinate step buy?

From the 3,752 sources, the longest ordinary interval that can be kept while reaching an outside 189-edge path has **165 edges**. Exhaustive regrowth from every literal 166-edge interval gave no outside path. Regrowth from the 165-edge intervals produced exactly four outside 189-edge paths. Two were the displayed paths from source 3186. The others came from sources 1839 and 1842, each at offset 1, followed by a 24-edge tail. All four full paths and their source placements are recorded. The direct comparison of each displayed path against every source, in both orientations and at all offsets, also gave a longest shared interval of exactly 165. [166-edge exclusion](literal-166.json) · [Four 165-edge witnesses](literal-165.json) · [Independent common-interval comparison](literal-matches.json)

| Coordinates omitted from the projection | Greatest retained length permitting escape | Outside shapes at that length |
|---:|---:|---:|
| 0 or 1 | 165 | 4 |
| 2 or 3 | 167 | 2 |

Omitting a single coordinate preserves the entire transition word: a projected step with unchanged position must use that unique omitted coordinate. Omitting two coordinates allows one occurrence of one omitted symbol to be replaced by the other. The displayed construction realises that substitution, and the 166-edge ordinary exclusion proves that some retained step must change in every placement of either 167-edge exit.

## Enumeration and checks

At 167 edges every 189-edge parent has 23 possible offsets and 84 choices of omitted triple. For each resulting projected walk the four-colour construction enumerates the possible fillings up to symmetry, then exhausts both free tails to a maximum target of 192. All source and result indices are relative to the 168-edge closure with its stored order, followed by cases discovered in this round. Retaining smaller parts of a longer path shows that a path above 192 could not occur within this family without a 192-edge path in the same census.

| Starting parents | New 189-edge shapes | Final 190-edge shapes | Final 191-edge shapes | 192-edge witnesses |
|---:|---:|---:|---:|---:|
| 3,752 | 2 | 1,042 | 131 | 0 |
| The 2 additions | 0 | Already counted | Already counted | 0 |

The search examined 7,252,728 source intervals and coordinate triples, 7,630,834 colourings and 112,038,011 free-tail states. All chart counts and positions were reconciled. Every output and predecessor was independently checked against the literal source coordinates and the old set of isometry classes. [Enumeration](search.py) · [Independent replay](verify.py) · [Resource and execution receipts](runs/)
