# Choosing a native occupation and the opposite facet simultaneously

The input is the complete Round 326 native census for each 88-edge subwindow of the original arm. An entry records the entire native occupation and its set of crossings. The first window has 33 occupations and 99 crossing choices with main length exactly 88. The second has six occupations and 18 choices. Each window has another six occupations restoring the original 89-edge arm. Round 326 already excludes those six at every length of at least 191. [Input charts and ordered examples](../../326-rebuilding-two-connectors/geometry/shortened.json) · [Native census](../../326-rebuilding-two-connectors/geometry/README.md)

For a given set of charts the formula requires at least one selector. Its implications fix every variable native site, include the opposite mirrors of all crossings, and forbid the other mirrors of its native sites. Sites fixed across all charts need no native variable. Far sites that are always forbidden need no variable either. Every other far site can be selected. This permits every connector, ordering and endpoint compatible with some selected chart.

Each selected far site must have total degree one or two. Its degree counts its potential native neighbour, including that neighbour's occupation variable when necessary. A far endpoint variable is equivalent to selection with total degree one. For each chart, count its native endpoints directly from its run tips and crossings. Two unary variables record that count. Exactly two endpoints in the entire graph are required. Separate lower bounds on the two parity counts implement the threshold. At an odd threshold both parities have the same requirement. At an even threshold the two majority choices cover all lengths from the threshold upwards.

The selected graph thus consists of a path and possibly cycles. For a discovered cycle, forbid joint selection of all its sites, counting optional native sites as well as far sites. Permanently selected native sites can be omitted from this clause. A valid path cannot select every site of any ambient cycle. The same reasoning permits initial cuts from short opposite paths joining the two tips of a native run. In a four-dimensional face, deleting the optional native sites from a valid solution leaves a linear forest. Its fixed native and selected far sites therefore obey the inherited four-face bounds even when native masks vary.

A connected solution supplies ordered vertices checked for distinctness, all pairwise adjacencies and its exact crossings. An exclusion requires a saved LRAT proof replayed against the final DIMACS formula. Reproduction uses the listed input chart indices, threshold, parity and recorded cycle cuts. An exhausted time allowance leaves that decision open. [Joint encoding](joint.py) · [Resource-limited execution](run.py)

Two further necessary conditions are available for selected calculations. The mirror transfer applies at thresholds of 191 or more on a chart where the released tip has exactly one native neighbour. The Round 326 transfer requires exactly one of the two opposite mirrors to be occupied. The chart specifies the crossing at the retained tip, so the selector fixes the other mirror.

The optional four-face calculation enumerates every subset of each available opposite four-face. For each chart it requires the mirrors of the crossings in that face, omits the other native mirrors, and checks that the remaining selection is a linear forest. Its crossed sites can have at most one horizontal neighbour. The two crossed ends of the same native run cannot be connected within this opposite face, since their union with that native run would contain a cycle. Taking the largest allowed size over the charts gives a valid unconditional bound on that face. Only an improvement over its earlier four-face bound is added. [Local enumeration](chart_faces.py)

## Certified scope

Each row below excludes **all lengths from 191 upwards** under the indicated native conditions. The chart indices for a window refer to its zero-based list in the Round 326 census. No recorded exclusion requires a final cycle cut beyond the initial cycles. Each final proof was trimmed and replayed. [Decision records and proof hashes](results.json) · [Compressed LRAT certificates](proofs)

| Retained interval | Native occupations | Occupations | Crossing choices | Additional constraints used |
| --- | --- | ---: | ---: | --- |
| Donor vertices 1 through 89 | All with main length exactly 88 | 6 | 18 | None |
| Donor vertices 0 through 88 | Native 43 absent | 6 | 18 | Two-mirror transfer |
| Donor vertices 0 through 88 | Both returns have three edges, indices 8, 14 and 28 | 3 | 9 | None |
| Donor vertices 0 through 88 | Native 43 present and an additional singleton, indices 16, 18 and 20 | 3 | 9 | Upper capacities strengthened on 93 opposite four-faces |

The Round 326 theorem covers the six occupations in each window that restore the 89-edge arm. Consequently donor vertices 1 through 89 with two nonterminal returns have maximum at most 190, even allowing native growth and arbitrary total length. For the first 88 edges, the combined calculations in the table leave 21 native occupations with 63 crossing choices for individual examination. Each contains 43 and exactly three native components. Ten have two two-edge returns, and eleven have a two-edge and a three-edge return. The full 99-chart search for this window reached its 65-second limit. Its outcome supplies no additional exclusion.

## Individual native occupations

The individual calculation uses the fixed-occupation formula of Round 326 with the main run and two returns from the indicated chart index. The opposite mirrors of all internal native sites are forbidden, both tips of each return must cross, and at least one tip of the main run must cross. Its three possible main crossing choices are covered in one formula. Four-face capacities use all three corresponding charts. Parity counts, cycle cuts, witness extraction and LRAT verification have the same interpretation as in the joint calculation. Each decision is recorded before the next worker starts. [Serial calculation](batch.py) · [Fixed-occupation formula](../../326-rebuilding-two-connectors/decisions.py)

Fourteen additional occupations exclude all lengths from 191 upwards. Their indices are 0, 1, 2, 3, 5, 6, 9, 11, 12, 21, 22, 25, 26 and 27. Only indices 4, 7, 10, 13, 15, 17 and 19 remain undecided at the 191-edge threshold. The opposite-facet sites were unrestricted in all fourteen exclusions.

At 192, the two parity thresholds both exclude chart index 17. Index 7 excludes the threshold requiring at least 97 even and 96 odd vertices. Since every path of at least 193 edges has at least 97 of each parity, a record in case 7 must have exactly 192 edges and odd endpoints. The other tested parities that reached the time limit remain open. The two parities of index 19 were not run.

Consequently only six native occupations from the first window remain possible at 192. Indices 4, 7, 10, 13 and 19 each have a two-edge and a three-edge return. **For two returns of exactly two edges, the only remaining occupation is index 15**, with native runs `42, 43, 47` and `56, 60, 62`, and no singleton. Each of the six occupations still allows three main crossing choices at the native level. The second window excludes all lengths of at least 191. The ledger contains 21 distinct replayed certificates totalling 139,889,705 compressed bytes.
