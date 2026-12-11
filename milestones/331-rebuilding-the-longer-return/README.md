# Round 331. Rebuilding the longer return throughout its native compartment

Keep the 12-edge arm from 34 to 36 and the marked 35-edge arm from 201 to 133 in the native facet. A vertex in any other native component must avoid both arms and every native neighbour of either arm. The remaining 77 vertices split into two connected graphs of 18 and 59 vertices. The following results require one nonterminal return in each graph, with both tips crossing to the opposite facet. [Fixed arms and complete labelled graphs](census.json)

| Native graph | Graph edges | Maximum return length | Longest paths up to reversal |
|---:|---:|---:|---:|
| 18 vertices | 23 | 13 | 1 |
| 59 vertices | 110 | 35 | 858 |

The enumeration extends a path at its current tip and removes every unused neighbour of the departed tip. This visits each oriented induced path once. The counts of oriented paths, including single vertices, are 1,656 and 248,594,857. An independent recurrence reproduces the extremal lengths and multiplicities at each starting site. All 858 longest paths pass pairwise checks. [Primary enumeration](Census.cpp) · [Complete long-return catalogue](maximum-59.json.gz) · [Independent recurrence and checks](audit/README.md)

Two longest paths are joined by an exchange if their vertex sets differ by one deletion and one insertion. The 858 paths give 1,862 such pairs in 15 connected components. The old family of 348 paths is exactly one component. The other 510 require at least two simultaneous replacements to leave the old component while maintaining the maximum length. Native vertex 42 extends the 12-edge arm for every one of the 858 choices. Vertex 193 extends the 35-edge arm for just 24, distributed over six of the other components. Both extensions can coexist on all 24. These are all extensions at the four arm tips with both designated runs kept at maximum length. [Exchange graph, stabiliser and extension proof](geometry/README.md)

## Reconstructing the native returns from the opposite facet

Fix the entire opposite occupation. Its induced graph must be a disjoint union of paths, including isolated vertices. A fixed native arm crosses at every tip whose mirror is occupied. Each must cross at least once. Let their total number of crossings be $h$. The two other returns supply four further crossings. Contract the four native paths and the $c$ opposite components. For the resulting graph to be a tree requires $h+4=4+c-1$, so $c=h+1$. Every crossing uses an opposite vertex of internal degree at most one.

Choose two such tips in each native compartment, from different opposite components. Reject a choice if its crossings produce a cycle in the contracted graph. At every other occupied opposite site, its native mirror is forbidden to the two new paths. The two longest induced tip-to-tip paths can now be found independently, since the compartments are nonadjacent. Their union with the fixed arms and the entire opposite occupation is a connected induced path. Conversely every admissible completion occurs among these assignments. The two global endpoints and the traversal order are unrestricted. [Opposite-first construction](Facet.cpp) · [Bounded opposite changes and ordered witnesses](nearby.py)

The table allows each of the two nonterminal returns to take any positive length. Each change is relative to the indicated opposite occupation, counting an omitted old site and an inserted new site separately. A maximum of 191 in this table concerns only the stated edit neighbourhood and fixed arms.

| Opposite parent | Fixed-arm extension | At most omitted / inserted | Exact maximum |
|---|---|---:|---:|
| Marked 174-edge snake | Neither | 2 / 2 | [174](fixed-far-marked-2-2.json) |
| Round 330 shortcut at 189 | Neither | 2 / 2 | [189](fixed-far-exact189-2-2.json) |
| Aligned record 18 | Neither | 1 / 1 | [No path](fixed-far-record18-1-1.json) |
| Aligned record 18 | Neither | 2 / 2 | [189](fixed-far-record18-2-2.json) |
| Round 330 shortcut at 189 | 42 | 2 / 2 | [191](fixed-far-exact189-42-2-2.json) |
| Aligned record 18 | 42 | 3 / 3 | [191](fixed-far-record18-42-3-3.json) |
| Aligned record 18 | 42 and 193 | 3 / 3 | [No path](fixed-far-record18-42-193-3-3.json) |

The three 191-edge witnesses recovered in these searches are isometric to archived records 2, 20 and 18. The enumeration with both extensions permits shorter returns as well as the 24 maximum ones. Within three omissions and three insertions it gives no snake of any length using the stated four components. The continuing construction starts from the 510 other maximum longer returns, and frees the opposite occupation. [Independent witness audit](audit/witness-replay.json) · [Marked route](../../further-research/routes/ACTIVE.md) · [Compiled papers](manuscripts.json)
