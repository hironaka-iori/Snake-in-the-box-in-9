# Donor 59 in long archived snakes with two returns

Consider the 5,394 shapes in the Round 322 closure. Choose any coordinate facet and one maximal consecutive run of a snake in that facet. Require at least two *other* runs in the same facet to be entered and left by crossings. All cube isometries and both traversal directions are allowed. The donor interval is always taken from the first 89 edges of donor 59. A prefix starts at its vertex zero. [Round 322 closure](../../322-shortening-the-retained-arm/fold/recolouring.md)

| Archive | Shapes | Full run | Donor interval | Donor prefix | Full run with two short returns | Donor interval with two short returns | Donor prefix with two short returns |
|---|---:|---:|---:|---:|---:|---:|---:|
| 191 edges | 131 | 46 | 35 | 22 | 15 | 14 | 8 |
| 190 edges | 1,042 | 74 | 47 | 22 | 26 | 15 | 8 |
| 189 edges, original catalogue | 3,754 | 74 | 47 | 22 | 26 | 19 | 9 |
| 189 edges, additions through Round 322 | 467 | 71 | 35 | 22 | 22 | 15 | 9 |

Every maximum in the table is attained. The final three columns require at least two other nonterminal runs of exactly two edges. With that requirement, the native facet has at least nine components in the whole catalogue, at least ten in the 190-edge group and at least thirteen in the 191-edge group. Thus none of these archived paths realises the three- or four-component native occupation of the marked construction. Even allowing the two returns to have arbitrary lengths, an 80-edge interval cannot be taken from a single native run of any of these shapes.

The 190-edge path at catalogue index 883 contains donor vertices 23 through 70 in their given order, starting at path index 90. The six crossings separate runs of 6, 34, 47, 47, 32, 13 and 5 edges. The fourth run is the donor interval, and the other nonterminal native runs have 34 and 13 edges. Among the 191-edge paths, a 22-edge *initial* donor interval is attained by index 23, with a 59-edge and a 13-edge nonterminal return. The labelled sequences accompany every donor maximum in the table. In each sequence the native facet has coordinates 0 through 255, the matching vertices equal the donor labels exactly, and the source index is zero-based in its row's group. [Ordered constructions, crossing orders and counts](matches.json)

## Enumeration and replay

The scan cuts every input at each of its nine crossing directions. It groups alternating runs by facet and removes the marked run before counting returns. Two transition words agree up to a cube isometry exactly when equal coordinates occur in the same positions in both words. The first vertex determines the translation. The scan matches 12 initial transitions by their first-occurrence labels and extends each match until a coordinate assignment becomes inconsistent. Each maximum obtained this way is at least 12. The shorter two-return prefix comparison matches from donor vertex zero directly at every starting position. [Enumeration](scan.py)

The replay represents each coordinate by the set of transition positions in which it occurs. The resulting unordered partition is independent of coordinate labels. For each claimed maximum it checks every eligible run for a matching window one edge longer, including both orientations. Every longer match would contain such a window. It also independently checks every pair in each supplied sequence, the labelled donor interval and its two returns. [Replay](replay.py) · [Coverage and results](replay.json)

The first three groups follow the Round 309 donor ordering. The final group appends the 466 Round 321 words to the comparison, followed by the one new Round 322 word. These four groups give the complete Round 322 closure. The conclusions concern that finite collection. [Original catalogue reader](../../309-rebuilding-the-missing-face/transplant/scan.py) · [Round 321 additions](../../321-rejoining-a-severed-arm/exchanges.md) · [Round 322 addition](../../322-shortening-the-retained-arm/fold/additional-189.json)
