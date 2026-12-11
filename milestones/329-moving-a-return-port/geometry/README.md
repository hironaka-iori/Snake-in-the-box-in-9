# Moving the tip of a returned native run

Fix one of the eight donor-labelled paths saved for the 190- and 191-edge groups in Round 327. Retain the marked donor interval and every native run except the one being changed, with its entire support. Choose any other nonterminal native run. Delete one of its sites and introduce one previously unoccupied native site. Require the resulting component to be an induced path of the same length, anticomplete to the other native runs, with a different unordered pair of endpoints. Both ends of the changed return must cross in any eventual construction. Reversal counts once. No restriction is placed on the future opposite-facet occupation in this native classification.

**There are four moves on each primary labelled path.** All four on the 190-edge path change its 34-edge return. Its 13-edge return has none. On the 191-edge path attaining the longest donor interval, all four change the same returned run, numbered 2 in the alternating list. The two marked donor intervals are donor 59’s vertices 23 through 70 and 48 through 83 respectively.

| Labelled path | Native site removed | Native site added | New return tips, in displayed order | Far sites necessarily added | Far sites necessarily removed |
| --- | ---: | ---: | --- | --- | --- |
| 190, index 883 | 180 | 133 | 181, 133 | 437, 389 | 385 |
| 190, index 883 | 185 | 161 | 180, 187 | 443 | 385 |
| 190, index 883 | 152 | 145 | 180, 156 | 412 | 385 |
| 190, index 883 | 11 | 131 | 180, 27 | 283 | 385 |
| 191, index 2 | 75 | 77 | 77, 26 | 333 | none |
| 191, index 2 | 122 | 107 | 114, 26 | 370 | 331 |
| 191, index 2 | 97 | 67 | 96, 26 | 352 | 331 |
| 191, index 2 | 25 | 11 | 29, 26 | 285 | 331 |

The last two columns follow from the changed component alone. The opposite mirrors of its two tips are required, and the mirrors of its internal sites are forbidden. Additional opposite-facet changes may be necessary for a full snake. Every 192-edge result on the marked 190-edge path would have at least three opposite sites outside the original path, since the native count is preserved, two more vertices are required in total, and far site 385 must be removed.

## Complete list of types

Let the old return run from \(L\) to \(R\). If its removed site is an endpoint, the retained vertices form one path. The added site must meet exactly one end of that path. Attaching at the newly exposed end substitutes a new tip for the deleted tip. Attaching at the other end shifts the path by one site and changes both old tips.

If an interior site \(c\) is removed, write the old path as \(L,\ldots,a,c,b,\ldots,R\). The two remaining fragments have endpoints \(\{L,a\}\) and \(\{b,R\}\), allowing equal endpoints on a singleton fragment. The new site \(x\) must have exactly one neighbour on each fragment. Both neighbours must be fragment ends. Thus its two contacts form one of the four pairs in \(\{L,a\}\times\{b,R\}\). For contacts \(a,b\) the unordered tip pair stays unchanged. For contacts \(a,R\) the new order is \(L,\ldots,a,x,R,\ldots,b\). Contacts \(L,b\) give the reversal of the corresponding operation at the other end. Contacts \(L,R\) give new tips \(a,b\). The actual sets of old and new tips distinguish these cases when a fragment is a singleton. In a hypercube any two distinct vertices joined by two steps are at distance two and have exactly two common neighbours, which gives all candidates for an interior deletion.

These conditions suffice whenever \(x\) has no additional contact with either fragment or with any other native component. A move with an interior deletion and two changed tips occurs already for the single three-cube path \(0,1,3,7,6\). Delete vertex 3 and add 4 to obtain \(1,0,4,6,7\). This type is absent among the eight labelled nine-cube inputs.

## All eight saved alignments

| Round 327 group and attained donor maximum | Seed index | Tip substitution | Shift between ends | One fragment reversed | Total moves |
| --- | ---: | ---: | ---: | ---: | ---: |
| 190, initial interval with two short returns | 82 | 4 | 0 | 1 | 5 |
| 190, any interval | 883 | 0 | 1 | 3 | 4 |
| 190, any interval with two short returns | 15 | 2 | 4 | 0 | 6 |
| 190, initial interval | 239 | 0 | 2 | 3 | 5 |
| 191, initial interval with two short returns | 3 | 2 | 2 | 1 | 5 |
| 191, any interval | 2 | 1 | 0 | 3 | 4 |
| 191, any interval with two short returns | 2 | 10 | 6 | 0 | 16 |
| 191, initial interval | 23 | 0 | 2 | 3 | 5 |

The 50 moves count these eight **labelled alignments**. Index 2 at 191 appears with two different splitting coordinates. The shortened-return criterion in the source names the alignment. The changed component can be any nonterminal native run other than the marked one. The catalogue gives the original ordered seed, marked run, labelled donor interval, complete ordered replacement, both old and new return tips, their opposite mirrors, and the far differences already forced by the native exchange. Both directions of the replacement remain available to a construction. [Ordered catalogue](catalogue.json) · [Source alignments](../../327-releasing-a-tip-for-two-returns/nearby/matches.json)

The first enumeration generates candidates from fragment endpoints and walks each induced native support. A second scan visits every allowed unoccupied site after each deletion, counts its contacts with the remaining original sites and checks whether it restores connectivity and the required endpoints. Both lists agree for every deleted site. The original sequences were verified on all vertex pairs and their donor subpaths were checked in the original labels. [Enumeration and replay](exchanges.py)

The 96-to-98 eight-cube construction belongs to the one-fragment reversal case. Delete native site 121 and insert 253. The old tips 202 and 245 become 202 and 113. The changing tip requires the new opposite site 49 and excludes the former opposite site 181. The calculated replacement agrees with the complete returned run of the 98-edge path, up to reversal. Both ordered full paths are supplied, with native side 1 of coordinate 6 in the original labels. [Eight-cube control](eight-cube-control.json)
