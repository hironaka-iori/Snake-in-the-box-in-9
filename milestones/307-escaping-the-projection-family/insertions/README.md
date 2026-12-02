# How many coordinate directions must change in a 192-edge snake?

**Theorem (one inserted edge).** Take the transition word of any 192-edge snake in the nine-cube, remove any one of its 192 symbols, and align the remaining 191 symbols with any of the 131 archived 191-edge snakes. Allow either orientation and any renaming of the axes. At the positions where the two words disagree, the two symbols together involve **at least five distinct axes**. In particular, at least three aligned positions differ after the deletion. The claim applies to every such alignment, including a deletion at either end.

### Proof from the finite enumeration

Suppose that all unequal pairs used at most four axes. Omit a set of four containing them and project onto the other five. Every aligned transition then agrees, including the positions where both projected transitions are zero. The deleted transition projects either to zero or to one of the five retained directions. After aligning the initial vertices by a translation, the projected target is obtained by inserting that single transition into the projected donor word. This includes the translation of the entire projected suffix when the extra step is visible. Reversing a solution reverses the full construction, so one stored orientation per donor suffices.

For every donor, omitted quartet, insertion slot and projected step, the complete lift problem was solved or contradicted. The number of cases is $131\binom94\cdot192\cdot6=19{,}014{,}912$. No case reached its search limit and no case admitted a lift. Each unequal position can involve at most two distinct axes, giving the assertion about three positions. Round 306 had excluded a discrepancy supported on three directions. [Earlier enumeration](../../306-joining-interior-segments/README.md)

| Four-omitted-axis insertion cases | Count |
|---|---:|
| An individual four-cube fibre cannot realise its required paths | 18,261,670 |
| Contradiction after identifying required equal corners or fixing a fibre | 172,356 |
| Remaining global corner assignments exhausted | 580,886 |
| Unresolved | 0 |
| Valid 192-edge lifts | 0 |

The three disjoint ledgers cover donor indices 0–43, 44–87 and 88–130. They include case counts for each donor, the input and solver digests, and total branching counts. [First 44 donors](records-all-0-44-m0-511-cap20000.json) · [Next 44](records-all-44-88-m0-511-cap20000.json) · [Last 43](records-all-88-131-m0-511-cap20000.json)

### One complete turn of the 192-edge coil

Choose a starting vertex of the published 192-edge coil, go once around it and include the starting vertex a second time. The 193 positions prescribe a projected trace. No 192-edge snake agrees with any such trace on five retained coordinates. This includes every starting point, coordinate choice, cube isometry and direction of traversal. Of the $192\binom94=24{,}192$ cases, 12,706 failed within a single fibre. All remaining 11,486 failed under the constraints between visits and neighbouring fibres. [Coil ledger](coil-all-0-192-m0-511-cap30000.json) · [Original coil and provenance](../../243-coil-opening/README.md)

### How the lifts were decided

At a fixed visible vertex, the required adjacencies are the disjoint union of the runs of consecutive visits there. Their vertex counts determine the unlabelled forest. For each run of odd order also record the private parity of its endpoints. This information classifies the forest with its two parity classes specified. Enumerating the 65,536 subsets of the four-cube gives 118 possible types, including the empty type. Every impossible type rejects the trace immediately. An independent calculation obtains the same catalogue from the matrix criterion. [Catalogue and theorem comparison](../fibres/spectrum.json)

For each possible type, the number of labelled placements equals the number of matching vertex subsets times the number of parity-preserving automorphisms of the path forest. Equal component types may be permuted. Exactly the odd-order paths with at least three vertices may independently reverse. The orbit size of one labelled placement is 192 divided by the order of its pointwise stabiliser. To compute the stabiliser, subtract the first occupied vertex from all the others over the binary field. A coordinate permutation fixes this list precisely when it permutes identical coordinate columns. Its translation is then uniquely determined and has even parity. When the orbit size equals the total number of placements, a single representative can be fixed at that site. This applies to 50 of the 118 types. Only one site's placement is fixed globally. The remaining variables are solved using the binary relations between visited positions at equal or adjacent visible vertices. [Local catalogue and search](Screen.cs) · [Global corner constraints](../../306-joining-interior-segments/colour/Four.cs)

As positive controls the same operation reconstructed Carlson's 98-edge snake from its 97-edge prefix and a 191-edge nine-dimensional snake from a 190-edge prefix. Each output was checked directly against its projected source and against all cube adjacencies. [Eight-dimensional construction](control8-ends-0-1-m0-255-cap3000.json) · [Nine-dimensional construction](control9-ends-0-1-m0-511-cap3000.json) · [Input preparation and witness verification](insert.py)
