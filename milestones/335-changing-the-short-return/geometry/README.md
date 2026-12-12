# Changing the shorter native return

Fix the marked native arms with tips 42, 36 and 201, 133, with 193 absent. In the two disjoint compartments choose one 12-edge short return and one 35-edge long return. Both designated returns cross the facet at both of their tips. There are exactly four native components. Let $f_v=256+v$ denote the opposite vertex with eight-bit projection $v$.

## Exact reductions for all 9,438 placements

The eleven short choices give six pairs of tips. The 858 long choices give 140 pairs. For fixed pairs, the opposite occupation can complete at least one of the corresponding native alternatives precisely when it avoids the interiors of some short choice and some long choice and the resulting graph on the opposite sites and the four contracted native runs is a path with the prescribed crossings. Native sites in the short compartment are disjoint and nonadjacent to those in the long compartment. Hence the two interior-avoidance conditions can be imposed independently. For any successful assignment one may choose independently a supporting short path and a supporting long path and expand the four contracted native runs. The resulting length depends only on the 99 native sites and the number of selected opposite vertices.

For each tip pair, forbid the mirrors of all common native interiors. From the remaining interior sets form the inclusion-minimal sets meeting every alternative. The projected opposite occupation must avoid containing any of these transversals. Conversely, if it avoids them all then at least one alternative has every interior mirror free. Dualising the listed transversals a second time recovers the original native alternatives in each of the 146 groups. The long groups have a total of 3,491 binary, 1,737 ternary, 445 four-site and 100 five-site prohibitions, in addition to their common interiors. [Generator and duality check](ports.py) · [All 146 groups and conditional clauses](ports.json.gz)

| Short tips | Placement indices | Additional projected opposite sets prohibited |
| --- | --- | --- |
| 160, 178 | 0 | None |
| 161, 171 | 1, 4, 6 | $\{167,182\},\{180,183\},\{182,183\}$ |
| 161, 181 | 3 | None |
| 161, 186 | 2, 5, 7 | $\{167,182\},\{180,183\},\{182,183\}$ |
| 178, 180 | 8, 10 | $\{171,185\}$ |
| 178, 189 | 9 | None |

Short 10 transfers to short 8 at the same length and with the same opposite vertices whenever $f_{171}=427$ is absent. The reverse transfer holds when $f_{185}=441$ is absent.

## The 418 placements with long tip 75

| Other long tip | Long placement indices |
| ---: | --- |
| 7 | 99 |
| 25 | 254 |
| 26 | 304, 329, 339, 341, 354, 378, 392, 394, 408 |
| 69 | 533, 541, 545, 552 |
| 81 | 566, 567, 571, 572 |
| 88 | 554, 556, 558, 560 |
| 94 | 555, 557, 559, 561 |
| 103 | 573 |
| 121 | 570 |
| 122 | 562, 563, 564, 565, 568, 569, 574, 575, 576 |

Select exactly one of these ten partner labels and one of the six short pairs. The exact long-support compatibility condition has 102 distinct forbidden far sets and uses 12 shared membership variables, giving 114 clauses. The analogous short condition uses 15 sets and three variables, giving 18 clauses. These counts omit the fixed interior units, pair selection, mandatory crossings and global path conditions. For a forbidden set $B$, its clause requires either an unoccupied vertex in $B$ or a selected label that permits $B$. The catalogue gives the permitted labels for every such set. Under each fixed label, removing redundant sets reproduces that label's separately derived minimal transversals. Each nine-member long-tip class has 36 additional transversals. Each four-member class has 25.

## Transfers to the maximum 13-edge short return

Every 12-edge return shares exactly one tip with the unique 13-edge return. Denote their respective nonshared tips by $t,u$. In a source snake of length $L$, follow the opposite segment from $f_t$. Suppose it reaches $f_u$ in $d$ steps before crossing back to the native facet. Replace the entire native short path by the 13-edge path and delete the first $d$ vertices of this opposite segment, retaining $f_u$. This gives an induced snake of length $L+1-d$ whenever no new native interior has a surviving opposite mirror. The moved crossing now uses $u,f_u$. Every other edge within and between the two retained sides is inherited from the old path. An occupied induced opposite route between the stated mirrors suffices to apply the operation, since $f_t$ has its native crossing and each internal route vertex already has two neighbours.

The Round 334 ceiling of 191 across all long placements excludes any completion of length at least 192 with the following local patterns.

| Short index | Pattern excluded everywhere |
| ---: | --- |
| 0 | $f_{161}$ occupied |
| 2 | $f_{178}$ occupied |
| 5 | $f_{178}$ occupied, $f_{167}$ and $f_{183}$ absent |
| 7 | $f_{178}$ occupied, $f_{167}$ absent |

For long 378, 408, 563 and 565 the sharper earlier ceiling is 187, so every such pattern with $d\le5$ excludes length 192. The catalogue enumerates induced routes of at most five steps, checking the four existing native components and the compulsory opposite tips together for acyclicity and maximum degree two. The surviving pattern counts, in short-index order from 0 to 10, are $1,6,1,0,7,1,5,1,8,10,6$ at each of the four long placements. Each pattern lists the opposite route and the new interior mirrors which must be absent. For example, for short 10 the occupied route with projections $180,164,160,161$ and absent $f_{189}$ gives length $L-2$ after transfer. Thus it excludes even length 190 at these four placements. [Prior 187-edge ceilings](../../333-releasing-a-second-connector/README.md) · [Round 334 ceiling](../../334-rebuilding-all-long-returns/geometry/coverage.md)

There are further restrictions at short 0 and 2 in every long placement. For these two, $u$ is an additional native endpoint adjoining $t$, with no other native change. For a candidate of length at least 192, $f_u$ is already absent. Let $f_z$ be the unique opposite neighbour of $f_t$ along the snake and set $w=z\mathbin{\mathrm{xor}}t\mathbin{\mathrm{xor}}u$. In each of the six possible horizontal directions at each tip the catalogue checks that native $w$ is absent for all 858 target placements. Write $H=N(u)\setminus\{t,w\}$ and $K=N(w)\setminus\{u,z\}$ in the projected eight-cube.

If $f_w$ is occupied and every mirror of $H$ is absent, replace the segment $t,f_t,f_z,f_w$ by $t,u,f_u,f_w$. If $f_w$ is absent and every mirror of $H\cup K$ is absent, replace $t,f_t,f_z$ by $t,u,f_u,f_w,f_z$. The first move preserves length and the second adds two edges. Both give the excluded 13-edge native return, with $u$ crossing, since the absence conditions rule out every new far chord. Consequently if none of $H$ is selected, $f_w$ must be absent and at least one mirror of $K$ must be occupied. The exact 12 direction records are under $\texttt{square_residuals}$.

## Local reconstruction from 191 edges

The twelve archived 191-edge placements using the canonical native arms have short length 12 or 13. For each placement, orient the short return to preserve either of its two crossings. Choose any of the eleven new short paths having that same tip and any long placement with the original two long tips. Keep the connector at the preserved crossing. At the other crossing trim from zero to twelve old opposite vertices, always retaining an opposite anchor in that segment. Enumerate every induced opposite connection from the new far crossing to the retained anchor, preserving every other vertex.

Among the 559 distinct prefix/suffix pairs that survived the separate induced-path checks, every completion of length at least 187 had length 191 and used short 10 with long 339, 392, 568 or 569. The four stored ordered representatives each passed all 18,336 pairwise checks, the complete native occupation check and the two nonterminal return checks. Admissible new connections may use any vacant opposite vertices. The restriction is the retained suffix and the unchanged connection at the other tip. [Reconstruction](local.py) · [Ordered representatives and counts](local.json.gz)
