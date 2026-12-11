# Two returns in lower-dimensional optimal snakes

Choose a coordinate facet and mark one maximal run of the snake in that facet as the arm. Designate two different runs in the same facet as returns. Each designated return has a crossing at both ends. Other native runs may occur unless stated otherwise. All lengths count edges. An arm of maximum length among maximal runs also gives the maximum for a retained contiguous subrun.

| Paths examined | Both designated returns have two edges | At least one has two edges | Both lengths free | Both lengths free, exactly three native runs in total |
| --- | ---: | ---: | ---: | ---: |
| Every 26-edge optimum in \(Q_6\) | No such marking | 6 | 6 | 4 |
| Every 50-edge optimum in \(Q_7\) | 6 | 10 | 13 | 12 |
| Carlson’s 98-edge path in \(Q_8\) | 6 | 6 | 24 | 18 |

The entries are maximum marked-arm lengths. In the complete seven-cube catalogue and on Carlson’s eight-cube path, requiring exactly two other nonterminal native runs precludes even one two-edge return. In both banks, realising a pair of returns that includes a two-edge run requires at least three nonterminal native runs other than the marked arm. In the six-cube optimum, a six-edge arm has returns of two and three edges.

For a more detailed comparison, sort the designated return lengths as \(r\le s\). A row \((r,s,h)\) records an attainable pair and arm length \(h\). Discard the row whenever another attainable row has both return lengths no larger and an arm at least as long, with one strict improvement. The rows remaining are

| Catalogue | Return lengths and arm length \((r,s,h)\) |
| --- | --- |
| \(Q_6\) | \((2,3,6)\) |
| \(Q_7\) | \((2,2,6), (2,3,10), (3,3,13)\) |
| Carlson in \(Q_8\) | \((2,2,6), (3,3,16), (4,6,24)\) |

For example, an arm of at least 17 edges in Carlson’s path requires \(r\ge4\) and \(s\ge6\). A 24-edge arm attains both lower bounds together. In the facet with bit 7 set, the alternating maximal runs of the 98-edge path have lengths \(21,6,4,24,6,4,9,11,5\). The designated six-edge return precedes the arm, and the four-edge return follows it. Their opposite-facet connectors to the arm have four and six edges respectively. A further eleven-edge return also occurs. This split crosses the coordinate eight times. In the facet with bit 6 set, another 24-edge arm has exactly two other nonterminal native runs, with lengths six and fourteen. Its connectors have 18 and seven edges and the split crosses the coordinate seven times. The complete sequence has 99 distinct vertices. Inspection of all 4,851 vertex pairs found exactly the 98 consecutive adjacencies. [Ordered path and marked intervals](carlson.json)

The six-dimensional input comes from the two Round 272 enumerations of rooted snakes, which agree on the unique 26-edge transition word after translating the start to zero and numbering axes in order of first use. For seven dimensions, Palani’s twelve directed classes reduce to six under reversal. For eight dimensions, the scan covers Carlson’s path up to cube isometry and reversal. It gives no classification of other potential 98-edge shapes. [Six-cube enumeration and replay](../../272-forty-nine-edge-parents/q7-single-crossings-replay.json) · [Palani’s transcribed classification](../../270-optimal-seven-dimensional-arms/palani-q7.json) · [Eight-cube vertex source, donor 20](../../248-rooted-arm-capacity/parents.json)

For each distinct path, split its vertex sequence whenever the chosen coordinate changes, taking the two facet values in turn. For every marked run, examine every unordered pair of distinct other runs of its own facet whose two ends cross. This gives 14 marked triples in dimension six, 1,940 in dimension seven and 2,840 on Carlson’s path. Cube isometries permute the examined coordinate facets, and reversal preserves the lengths and the nonterminal condition. [Enumeration](optima.py) · [All return-length pairs and attainers](optima.json)

On the nine-dimensional route, the comparison suggests allowing both returns to lengthen or permitting a third nonterminal return. The numerical thresholds above apply only to the stated lower-dimensional paths.
