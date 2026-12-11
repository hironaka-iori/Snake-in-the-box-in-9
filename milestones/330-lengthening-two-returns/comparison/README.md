# Longer returns in lower-dimensional optimum paths

In each placement, one nonterminal native component grows by one or two edges. Every other native component has exactly its original support, including a second nonterminal return and a distinct component to mark as the retained arm. The opposite facet may change freely. We also recorded whether all crossings at the other components stayed fixed.

| Dimension | Parent shapes by edge count | Optimum targets | Qualifying parent shapes | Placements with gain one | Placements with gain two |
|---|---|---|---:|---:|---:|
| 6 | 616 of length 24, 51 of length 25 | The unique 26-edge shape | 159 | 380 | 138 |
| 7 | 570 of length 48, 38 of length 49 | All six 50-edge Palani shapes | 47 | 156 | 11 |
| 8 | 2,318 of length 95, 553 of length 96, 25 of length 97 | The 98-edge Carlson shape | 269 | 291 | 23 |

Round 272 supplies the complete six-dimensional parent set. The seven-dimensional parents are the distinct 48- and 49-edge entries of its single-crossing and 49-edge banks. The eight-dimensional parents are the union of the saved donor and arm banks from Rounds 248, 267, 270, 272 and 276. Counts in the latter two dimensions concern these parent banks. No completeness assumption on the eight-dimensional optimum classification is needed.

The placements fix a target sequence in its saved coordinates, a source facet normal, a target facet, the changed components and a cube isometry. They may include several placements of the same parent. To enumerate the isometries fixing the remaining support, choose any longest remaining source component. Its image must be a longest remaining target component with the same transition word up to permutation. Try every such target component in both directions. The facet normal and the transition word then specify the images of their axes. Permute the unused axes and check equality of the other supports and the required nonterminal role. A separate replay checks the defining conditions of all 999 reported placements, including each witness sequence against all vertex pairs. [Enumerator](alignment.py) · [Placement replay](replay.py) · [Q6 results](q6.json) · [Q7 results](q7.json) · [Q8 results](q8.json)

## One additional edge

The Q8 parent with 97 edges, recorded under `gain-1-moved-1`, keeps the entire 24-edge arm and the other six-edge nonterminal return. In the native facet with coordinate 6 equal to one, numbering from zero, prepend 82 to the 13-edge return beginning at 80. The two original steps through 80, 16 and 18 move to 80, 82 and 18. Vertex 16 is the former crossing partner of 80. Extending the far end by 0 then gives the 98-edge optimum. This changes one crossing of the modified return, preserves all crossings of the other components, removes one far site and adds one far site. The parent and optimum have horizontal run lengths

- 12, 6, 18, 24, 8, 13, 5, 4 before the change
- 13, 6, 18, 24, 7, 14, 5, 4 after it.

The 49-edge Q7 example also attains the optimum by one moved port. The three-edge return 27, 26, 18, 50 gains 51 after 50. Its far support loses 48 and gains 40. The 12-edge arm and the other three-edge nonterminal return stay in place. In each example replacing one side of a crossing square by the other gives one extra native site at the expense of one far site. Extension at an outer end supplies the increase in total length. [Q8 ordered sequences](q8.json) · [Q7 ordered sequences](q7.json)

## Two additional edges at fixed tips

An induced path with fixed tips has fixed length parity. A one-edge gain therefore changes a crossing tip. If a path grows at fixed tips while retaining every original site, the original edges already connect the tips and occupy both incident positions at every original interior vertex. At least one original site must disappear.

Suppose exactly one original site disappears in a two-edge gain at fixed tips. Write the consecutive old sites as $a,x,b$, where $x$ disappears. Deleting $x$ leaves two original path fragments. The retained edges and the fixed tips force each fragment to keep its order up to reversing the full path. The replacement joins $a$ to $b$ in four steps. The two distinct original axes occur an odd number of times. Repeating either of them three times would force an immediate repeated axis. The remaining two steps must use one third axis, and its two uses must occupy the first and last positions. An immediate repetition repeats a vertex, and repetitions separated by one step produce a chord. Thus for a third-axis bit $K$, the new segment is

$$
 a,\quad a\mathbin{\oplus}K,\quad c\mathbin{\oplus}K,\quad b\mathbin{\oplus}K,\quad b,
 \qquad c\in\{x,a\mathbin{\oplus}x\mathbin{\oplus}b\}.
$$

This gives a short complete list to check against retained native vertices. Each of the three inserted interior sites also forbids its opposite-facet mirror. If all original far vertices are to remain, the new path must avoid all those mirrors. In the Q8 96-edge example the 12-edge return replaces 88, 89, 91 by 88, 72, 73, 75, 91. Every far site and every crossing stays in place, giving the 98-edge optimum. All 15 fixed-tip Q8 placements found at gain two omit precisely one original native site and pass the enumeration above. The analogous Q6 change replaces 21, 29, 13 by 21, 20, 28, 12, 13 and gives 26 edges. A separate Q8 optimum placement extends both original tips with no native omission, replacing 254, 250, 122 by 238, 254, 250, 122, 106. This one preserves the 16-edge arm and changes four far sites in each direction. [Q6 ordered sequences](q6.json) · [Q8 ordered sequences](q8.json)

## All parents for the two local changes

The two specified moves can also be reversed directly from each optimum, independently of any parent bank. For a gain of one, remove one native tip of the designated nonterminal return, insert the new tip's far mirror in its place, and delete one far global end. For a gain of two at fixed tips, take any five-site interval of the designated return and replace its three interior vertices by one site adjacent to both retained ends. Keep only induced parents in which the designated return and another retained return are both nonterminal. At both gains every other native component must remain intact, and there must be a third component to mark as the arm. These inverses exhaust exactly the two specified moves for the given targets.

| Optimum bank | Ports moved, one-step square change and far-end extension | Fixed ports, two-edge native gain and fixed far occupation |
|---|---|---|
| Unique Q6 optimum | No parent | 1 parent shape, 2 marked moves |
| All six Q7 optima | 2 parent shapes, 4 marked moves | No parent |
| Carlson Q8 optimum | 1 parent shape, 2 marked moves | 3 parent shapes, 12 marked moves |

Two of the three 96-edge parents obtained from the Carlson optimum by the fixed-tip move were absent from the archived source sample. The common optimum interval is 155, 153, 137, 136, 138. Its three middle sites can be replaced by either 154 or 139. Restoring the five-site interval gives two additional independent examples that retain the complete far facet. [All ordered parents and move locations](inverse-moves.json) · [Inverse enumeration](inverse.py)
