# Recovering the 13-edge return in a 191-edge snake

The prescribed 13-edge return occurs with the entire 35-edge marked interval, the entire 35-edge longer return of representative 0 and the entire 12-edge fourth native interval in record 18 of Orland and co-authors. The native occupation has just one additional vertex, 42. It extends the 12-edge interval at 34 and moves its outgoing crossing to 42. Both designated returns are nonterminal. In the donor coordinates, the endpoints are 384 and 310. The nine consecutive facet runs have 7, 13, 25, 35, 13, 13, 25, 35 and 17 horizontal edges. The short return crosses at 178 and 161, the longer one at 75 and 26. The 191 consecutive pairs are the only adjacent pairs among the 18,336 unordered pairs of the 192 distinct vertices. [Ordered 191-edge snake and four placements](return-witness-191-18.json) · [Published archive](https://github.com/Math-AI-Caltech/Snake-in-the-Box)

**Removing 42 gives an explicit 189-edge snake with the exact 99 native vertices of representative 0.** Replace the five consecutive vertices (34,42,298,362,354) by (34,290,354). This moves the crossing back to 34. The four mandatory crossings at the two designated returns survive. The repaired sequence has 190 distinct vertices and precisely 189 adjacent pairs among its 17,955 unordered pairs. Its native support was compared directly with the four independently stored components. The earlier 174-edge start has representative 21 as its longer return. [Ordered 189-edge snake](return-witness-189.json) · [Independent pair and native-component checks](return_witness.py) · [Earlier 174-edge start](../../329-moving-a-return-port/longer-short-witness.json)

## Exact archive coverage

To place the short return, match its word of 13 coordinate changes in either direction. The changes immediately before and after the word must both use the same sixth axis. These conditions are necessary and sufficient for it to be an entire nonterminal run in a coordinate facet. The match fixes the five directions of the path, the crossing direction and the image of its first vertex. All six permutations of the three unused directions were tried. Every other native site and required return mirror was compared in the resulting coordinates. [Enumeration](short_return_donors.py) · [Placements, maxima and labelled sequences](short-return-donors.json)

| Archive | Shapes with this short return | Occurrences as complete nonterminal runs | Placements considered | Holding the whole main interval | Holding the main and the whole 12-edge fourth interval |
|---|---:|---:|---:|---:|---:|
| 191 edges, 131 shapes | 127 | 829 | 4,974 | 8 | 4 |
| 190 edges, 1,042 shapes | 871 | 5,012 | 30,072 | 17 | 7 |

Each of the four and seven placements in the last column also contains one of the 348 whole longer returns and all four required mirrors. All eleven have the corresponding 99-site occupation plus exactly site 42. The 191-edge indices are 18, 41 and 79 with longer representative 0, and 100 with representative 73. The 190-edge indices are 224, 225, 231, 543, 678 and 706 with representative 0, and 851 with representative 73. Hence none of the archived 190s or 191s realises any of the 348 exact native occupations with the two designated returns nonterminal. This claim concerns those 1,173 archived shapes. It permits all cube isometries and both orientations. [All matching maps and ordered paths](short-return-donors.json)

For representative 21 itself the greatest native intersection in either archive is 97 of 99 sites, over placements taking the prescribed short return to an entire nonterminal run. One attaining 191-edge path is member 36. It lacks native sites 107 and 152, uses 122 and 148 instead, and lacks opposite mirrors 282 and 370. An attaining 190-edge path, member 224, retains the full main and fourth intervals, omits 7 and 107, adds 22, 42 and 122, and lacks opposite mirror 370. [Precise alignments](short-return-donors.json)

The contributor's Track B fixed-facet decisions report that both exact 100-site occupations with the extra vertex 42 have maximum 191, even with all opposite sites and crossings free. The 191-edge attaining sequences establish the lower endpoints. The collaborator entries cover these larger native occupations. [Contributor review and evidence status](collaborators.md)

With site 42 removed from representative 0, the independent Round 330 decision at threshold 190 proves exact maximum 189 even with all opposite sites, component orders and both endpoints free, provided the two designated returns cross at both tips. The shortcut above attains it. [Checked free-facet decisions](../family/results.json) · [Exact hypotheses and verification](../family/README.md)

## How much opposite reconstruction does 189 allow?

In each of the four 191-edge placements, delete 42 and retain the order of the four native components. Free the complete opposite connector that used the crossing at 42, and allow arbitrary opposite extensions at both outer ends. Keep the other internal opposite connectors as they stand and retain the far neighbours of the first and last native blocks where the donor already crosses to its outer tails. The two fixed pieces and the two free outer anchors are recorded separately for each placement. For record 18 the free connector runs between native sites 34 and 75, and the outside tails start at opposite sites 434 and 282. The retained internal connectors run from 417 to 457 and from 389 to 292. [Exact fixed vertices and length counts](three-piece-repairs.json)

For record 18 there are 139 possible connectors before choosing the two tails. They give 110,222 ordered completions in all, with a unique maximum of 189. None of the other three placements has a possible connector with its specified exterior. To count them, remove from the opposite facet every site occupied by or adjacent to the fixed pieces, retaining adjacency to the connector’s two anchors. Extend a simple path from one anchor until its next step can enter the other. At each step forbid all unused neighbours of the previous site, which rules out every possible chord. For each finished connector use the same rule to enumerate the first tail, then the second with the first held fixed. Every valid choice has one such traversal in the donor orientation. A longer completion on the record-18 order needs a change to at least one of the two retained internal connectors, or a change to the outer anchors. [Exhaustive path enumeration](three_pieces.py)

## Which optimal five-cube returns can replace the short return?

The prescribed short return spans five axes. A direct enumeration of induced paths from vertex zero in (Q_5) gives maximum length 13. The optimal paths have four shapes up to translations, axis permutations and reversal. Each has 3,840 labelled undirected placements in (Q_5). The table uses first-occurrence labels for the axes and takes the smaller word under reversal. Only the marked shape occurs as an entire nonterminal facet run in either of the two nine-cube archives. [Small-cube enumeration and archive check](five_cube_returns.py) · [Attaining lower-dimensional placements](five-cube-returns.json)

Keep the 35-edge marked main interval and the 12-edge fourth interval fixed. Their closed neighbourhood leaves 77 native sites. For each of the 448 coordinate five-faces in the native eight-cube, try all 15,360 optimal five-cube paths and retain the placements disjoint from both fixed intervals and their neighbours. For each retained placement mark the vertices of the 348 candidate longer returns that would repeat or touch the new short return. The two rightmost columns give separate extrema over all these placements and longer returns.

| Shape | Compatible short placements | Minimum original long sites requiring deletion | Maximum original long interval retained, in edges |
|---|---:|---:|---:|
| 0123024102301, marked | 73 | 0 | 35 |
| 0123014021032 | 78 | 14 | 15 |
| 0123024012031 | 60 | 15 | 14 |
| 0123014312301 | 82 | 15 | 14 |

Thus a change to one of the other three optimal five-cube return shapes requires shortening or substantially rebuilding the longer native return in this placement. Restricting the short return to its original five-face, each of the three other shapes touches or repeats at least three sites of the two fixed intervals themselves. These minima concern necessary native edits, with no promise that the resulting pieces can be joined in the opposite facet. [Full placement census and minimisers](five-cube-returns.json)
