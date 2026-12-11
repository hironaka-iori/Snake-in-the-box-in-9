# Native sets for the 190-edge parent and its one-edge return cuts

Use the 190-edge parent numbered 883 in the Round 327 comparison, transformed into donor 59 coordinates. Its horizontal runs have lengths \(6,34,47,47,32,13,5\). The three native runs, in path order, go from 180 to 129, from 97 to 202, and from 36 to 42. The middle one is the 47-edge donor interval at offset 23. Retain all three indicated segments and require the two outer native components to cross at both ends. A retained segment may extend inside its native component.

With all three segments present, the set of 97 native vertices has only one possible additional site. Vertex 133 extends the 34-edge return at 129 to 35 edges. The marked arm and the 13-edge return have no extension. To see completeness, each internal vertex of each retained segment already has two path neighbours. Enumerate the 256 possible native sites, excluding the retained set and every site adjacent to a retained interior. Only 133 survives, and it is adjacent to the single retained tip 129.

| Omitted original tip | Newly exposed tip | Eligible sites outside the retained set | Occupation of 133 |
| ---: | ---: | --- | --- |
| None | — | 133 | Optional extension at 129 |
| 180 | 181 | 133, 180 | Optional extension at 129 |
| 129 | 1 | 129, 133 | Extension if 129 is selected, otherwise an optional isolated native endpoint |
| 36 | 37 | 36, 133 | Optional extension at 129 |
| 42 | 34 | 42, 133 | Optional extension at 129 |

All subsets of the eligible sites in each row occur. Across the five rows there are ten distinct native sets. Nine have three components. The exception has four, comprising the shortened 33-edge return ending at 1, the 47-edge arm, the 13-edge return, and the singleton 133.

Both tips of each nonterminal return must cross. The marked component requires at least one crossing. A singleton supplies one global endpoint, so it must be outermost in the order of native components. An outermost marked component may cross at its other tip as well. For each three-component set, the distinct orders, orientations and crossing choices up to global reversal give 16 arrangements with five crossings and 24 with six. For the singleton set there are 16 with six crossings and 48 with seven. All 424 arrangements across the ten distinct sets have checked witnesses. For each connector, a shortest path avoids the native mirrors other than its two ports, all incompatible port neighbourhoods, and the closed neighbourhoods of previously chosen connectors. The output contains the ordered connectors for every case. [Enumeration](geometry.py) · [Native sets and crossing counts](masks.json) · [Ordered configurations](ordered-joins.json.gz)

## Restoring a missing tip beside the crossing

Write \(v'=v+256\) for an opposite vertex. Let \(a\) be the exposed tip and \(b\) the omitted native neighbour. First assume \(b\) is absent and its only occupied native neighbour is \(a\). This holds for every omitted-tip mask except the singleton case. The shortened return crosses at \(a\), so \(a'\) must occur.

* If \(b'\) occurs, \(a,a',b'\) are consecutive. Replace \(a'\) by \(b\). The new tip crosses at \(b\) and the length is unchanged.
* If \(a'\) is a global endpoint and \(b'\) has no neighbour among the retained opposite sites, replace the ending \(a,a'\) by \(a,b,b'\). This gains one edge and preserves the crossing of the return.
* If the run continues, let \(y'\) follow \(a'\) away from the return and put \(d=a\mathbin{\oplus}b\mathbin{\oplus}y\). Suppose \(b'\) and \(d'\) are absent. Replace \(a,a',y'\) by \(a,b,b',d',y'\) if \(d\) is unoccupied, \(b'\) has no retained opposite neighbour and the only retained opposite neighbour of \(d'\) is \(y'\). This gains two edges.
* If \(b'\) is absent and \(d'\) is present, \(d'\) must follow \(y'\). Replace \(a,a',y',d'\) by \(a,b,b',d'\) if \(b'\) has no retained opposite neighbour other than \(d'\). The length is unchanged.

Here retained vertices exclude the removed segment vertices. The replacements connect exactly the stated consecutive vertices and eliminate every incompatible contact. Thus a bound on the intact family transfers to each indicated input, reduced by the gain where applicable. Witnesses for the replacements on these particular cuts are saved as ordered before-and-after paths. [Local restorations](restorations.json)

## Restoring the tip when 133 is a singleton

Assume the 33-edge return crosses at \(a=1\), the original tip \(b=129\) is absent, and 133 is a native singleton. Orient the path with 133 first. Suppose it traverses the crossing in the order \(1',1\). This occurs in 32 of the 64 possible arrangements, because reversing just the 33-edge run exchanges the tip facing the singleton.

If \(129'\) is absent, remove \(1'\). This separates the path between the component with endpoint 133 and the component starting at 1. Join 133 to 1 via 129, reversing the first remaining section. The only native neighbours of the inserted 129 are 133 and 1. Its opposite mirror is absent. The two original returns both cross, now with the longer one ending at 133. This restores the intact interval and the 35-edge return at the same total length.

If \(129'\) is present, it touches both compulsory opposite mirrors \(133'\) and \(1'\). Consequently the path starts \(133,133',129',1',1\). Replace this segment by \(133',133,129,1\). The terminal \(133'\) still crosses into the enlarged return. The replacement loses exactly one edge. In particular, selection of \(129'\) forces the singleton and long return to occur consecutively in the native order, with these exact local vertices. A construction in any of the other 32 arrangements must omit \(129'\).

If the intact family has maximum \(B\), this argument bounds the 32 indicated singleton arrangements by \(B+1\). With the mirror \(129'\) absent the transfer bounds them by \(B\). The ten direct exclusions below cover both mirror states at length 191.

The ordered parent has 191 distinct vertices, and only consecutive positions are adjacent in all 18,145 pair comparisons. The independent verifier also checks any later milestone witness against its saved cardinality, required vertices, banned vertices and facet runs where supplied. [Witness replay](witness.py) · [Audit receipts](witness-checks.json)

## The exact maximum with the intact segments or any one of the four cuts

For each of the ten exact native sets, the certificate requires the far mirrors of both ends of each designated returning *component*. In the singleton case it also requires the mirror of 133, the singleton’s only possible connection. An extended or restored return crosses at its actual tips. No additional far vertices or main-arm ports are prescribed. There is no restriction on the order or length of the two connectors, the outer ends, the number of crossings, or the other opposite-facet sites beyond the conditions necessary for an induced path.

To check soundness, consider any induced path in the stated family. Mark every fixed vertex and every chosen additional vertex. A candidate touching a fixed vertex which already has two fixed neighbours would violate degree two. A candidate joined to two vertices of the same fixed component would complete a cycle. These arguments justify the exclusions in the initial list of variables. At a selected vertex, the selected degree is one exactly at the two global endpoints and two otherwise. Every path of at least 191 edges contains at least 96 vertices of each parity. The endpoint and cardinality clauses therefore hold. The intersection with a coordinate face induces a linear forest. On squares and three-cubes the maximum sizes are three and five. For each four-cube, the independent capacity table gives the largest linear forest on the union of available and fixed sites. Subtracting the number of compulsory fixed sites gives the cap on further sites. The threshold-counter auxiliaries admit their literal counting assignment. These ten formulas have no further pins or cycle clauses.

The audit re-enumerated the native masks, restricted far ports, admissible variables and induced-forest capacities, then reconstructed the ten formulas independently using the project's low-level cardinality counter and the earlier four-cube audit. Each DIMACS digest matches the original checked UNSAT receipt, as does the decompressed proof digest. All ten cases exclude every length from 191 upwards. For the 190-edge parent at the threshold of 190, the audit also constructed a complete satisfying assignment to all 10,520 variables and checked each of its 66,574 clauses. The odd parity class is the majority.

Consequently the maximum is exactly **190 edges** for each of the five containment families: the three intact segments, or those segments after deleting any one of the four specified return tips. The original 190-edge parent witnesses all five, because a trimmed interval can extend to the original return. If a deleted tip must be absent, only the upper bound follows from this witness. The ceiling concerns the placed intervals and two required nonterminal native returns. [Independent reconstruction](formula_replay.py) · [Ten digests and the boundary assignment](formula-replay.json) · [Original proof records](../decisions-32810.json)

## Releasing the crossing requirement raises the maximum to 191

Retain the same 47-edge arm, the complete 34-edge interval, and the 12-edge interval from 37 to 42 obtained by dropping 36. Keep their relative placement. Every nine-cube snake containing all three intervals has **at most 191 edges**, with equality attained. The two outer intervals may now be terminal, extend, or connect in any order. The conclusion holds for every common cube isometry of the three intervals.

The two threshold formulas require only the 96 vertices of those intervals. They specify no crossings, endpoint positions, other native sites, selected opposite sites or forbidden vertices. Because each prescribed interval already induces a path, selecting all its vertices forces their consecutive order, up to reversal, in any containing induced path. At least 193 consecutive vertices guarantee at least 97 of one parity and 96 of the other. These are lower bounds on the full path, so the two majority choices cover every length from 192 upwards without requiring a 192-edge prefix to retain the intervals. Both independently reconstructed formulas have 12,091 variables and 75,453 clauses. Their digests and the two decompressed proofs’ digests match the original checked UNSAT receipts.

The 191-edge witness contains all three intervals. Its zero-based positions 0–12 run from 37 to 42, positions 61–108 run from 202 to 97, and positions 157–191 run from 129 to 180. The two shorter intervals are terminal. Its 192 vertices are distinct, and exactly 191 of the 18,336 pairs are adjacent, all consecutive. Requiring both of these intervals to lie in distinct nonterminal returned components gives the exact maximum 190 proved above. [Independent reconstruction and interval locations](containment.py) · [Formula digests and ordered positions](containment.json) · [Two checked refutations](../decisions-32816.json) · [191-edge witness](../witness-191-cb120203bd1f.json)
