# Audit of the 34-edge returns with tip 82

**The 128 placements with tip 82 have exact maximum 189.** Every one excludes lengths of 190 or greater. The eight archived 189-edge orders give attainment at each of 1645, 1652, 2641 and 2643. The first twenty checked formulae also exclude 192 across all 142 placements when the two seven-placement groups with tip 88 are included. Each of the three counts is recorded separately. [Audited cases and refutation receipts](coverage.json)

Fix the 13-edge native arm with tips 36 and 42, the 35-edge marked native arm with tips 133 and 201, and the unique 13-edge short return with tips 161 and 178. Choose a 34-edge long return with one tip at 82. These four paths are the entire native occupation and 193 is absent. The short and long designated returns cross at every tip. The opposite facet, the order of the runs and the global endpoints are free.

The independent Round 331 recurrence, rooted at 82 in the 59-site compartment, gives maximum length 34 and exactly 128 oriented maximisers. Each such return has one orientation starting at 82. The audit finds 128 distinct paths in the Round 336 catalogue, checks their ordered native neighbours against the union of the four components, and recovers one of them directly from the earlier recurrence's example. This establishes completeness of the following counts. [Independent rooted recurrence](../../331-rebuilding-the-longer-return/audit/census-59.json) · [Ordered 34-edge paths](../../336-removing-the-native-extension/next/paths-34.json.gz)

| Other tip | 7 | 11 | 25 | 26 | 69 | 81 | 84 | 88 | 103 | 107 | 121 | 122 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Returns | 2 | 9 | 1 | 39 | 8 | 8 | 4 | 6 | 2 | 9 | 1 | 39 |

## Extension mirrors

Write $f_v=256+v$. If native $u$ can be appended at a long tip $t$ and $f_u$ is already occupied, the consecutive segment $t,f_t,f_u$ can be replaced by $t,u,f_u$. The exact new native long path has 35 edges, the other runs are unchanged and the new crossing is at $u$. Since the only occupied native neighbour of $u$ was $t$, the new snake has the same length. Round 334 bounds every resulting configuration by 191. Thus any snake of at least 192 with this shorter long return must omit $f_u$. [The 35-edge bound](../../334-rebuilding-all-long-returns/geometry/coverage.md)

| 34-edge index | Old tip | New tip | Forbidden opposite vertex at 192 | Resulting 35-edge index |
| ---: | ---: | ---: | ---: | ---: |
| 1645 | 82 | 66 | 322 | 386 |
| 1645 | 82 | 83 | 339 | 387 |
| 1645 | 82 | 114 | 370 | 388 |
| 2643 | 82 | 66 | 322 | 487 |
| 2643 | 82 | 83 | 339 | 727 |

The audit tests all eight neighbour choices at each of both tips, verifies native adjacency against the entire occupation and checks that the resulting ordered path agrees with the named 35-edge catalogue entry up to reversal. At index 2641 there is one additional forbidden mirror, 274, from the extension by native 18. It does not occur in the extension list for 2643. Similarly 370 belongs to the list for 1645 alone in the pair 1645 and 1652. The three archived 189-edge paths at 1645 and the one at 2643 already omit all their respective forbidden mirrors. These implications do not restrict the SAT encoding, which independently allows every opposite occupation.

## Decisions and constructions

All native alternatives have 99 vertices, 49 of even and 50 of odd nine-cube parity. At threshold 192 a path needs at least 94 opposite vertices, including at least 47 even and 46 odd, since the full path has at least 96 vertices of each colour. The audit reconstructs the opposite domains independently from the native paths and compares them with the formula builder. For each checked union of labelled placements it independently counts the variable and clause totals, including the degree, endpoint, cardinality and face constraints, the initial forbidden circuits and any subsequently recorded circuit clauses. Receipt checks match the formula digest, dimensions and proof file, using the original LRAT replay or the compact verification inventory. The audit does not read or hash large proof files. [Decision procedure](../rebuild34.py) · [Audit](audit.py) · [Coverage snapshot and ordered-witness file references](coverage.json)

Eight inherited archive paths reach 189 at indices 1645, 1652, 2641 and 2643. Two further paths reach 184 at 1621 and 183 at 1654. The audit rechecks all 177,496 unordered pairs across these ten ordered sequences, exact native occupancy, and the occurrence of both designated returns strictly inside the snake. It also checks every new Round 337 witness and records the best upper and lower bound at each labelled return. [Eight 189-edge sources](../../336-removing-the-native-extension/next/eight-seeds.json) · [184-edge witness](../../336-removing-the-native-extension/next/witness-184-long34-1621.json) · [183-edge witness](../../336-removing-the-native-extension/next/witness-183-long34-1654.json)

Run `python -B geometry/audit.py` from the Round 337 directory for the current ledger. Add `--complete` to require that all 128 tip-82 placements exclude lengths from 192 upwards, or `--complete-all` to require the two additional groups below as well. The report keeps the three coverage counts separate.

## Alternatives when tip 82 moves

There are 279 long returns with tip 26 and partner other than 82, and 279 with tip 122 and partner other than 82. Every one contains 82 in its interior, so each 189-edge parent must lose opposite mirror 338. Each group contains 194 returns admitting no native one-site extension. Among all 279 choices in each group, there is a unique return requiring just this one mirror omission and no new opposite crossing. They are 1673 with tips 26 and 88, and 2858 with tips 88 and 122. Both are nonextendable. This count considers direct interior-mirror, extension-mirror and compulsory-crossing restrictions. Additional omissions follow from connectivity and degree. [Rankings and exact local enumerations](next-ports.json) · [Reconstruction](next_ports.py)

**Both alternatives attain 187 edges.** From archive 245 at 1673 and archive 1227 at 2858, substitute the native long path, delete opposite vertices 338, 345 and 349, and insert 343. The resulting induced path uses each new designated crossing. The first has global endpoints 310 and 384, the second 133 and 480. Each ordered witness passed all 17,578 pair comparisons. [187 edges at 1673](other-tip-1673.json) · [187 edges at 2858](other-tip-2858.json)

At 1673 this is the exact maximum if at most three old opposite sites may be omitted from the occupation of 245, 1225 or 1936. At 2858 the same assertion holds for 1227. Sites not in the old occupation may be added freely. Indeed, 344 is the required mirror of new native tip 88. In the initial occupation its neighbours are 88, 328 and 345, so at least one of 328 and 345 must disappear in addition to 338. There are 171 remaining choices per parent for two or three omissions. For each, any new far site must have at most two retained neighbours, each of degree below two. At two omissions at most one new far site qualifies. At three omissions the maxima are four, three, three and three across the four comparisons, whereas 192 would require six new sites. Checking every surviving subset large enough for 187 gives 231, 210, 204 and 201 trials respectively, all bounded by the attained 187. Thus a 192-edge construction from one of these parents needs at least four old opposite omissions and seven new sites.

The alternative closest to the archived native shape can require more changes in the opposite facet. At 1649 from archive 1936, just one native site changes, replacing 119 by 114, but the new mandatory mirror 373 of 117 has old opposite neighbours 309, 341, 357, 369, 372 and 501. At most one can remain when the native crossing is present. At 1337 with tips 21 and 122 from archive 1227, the new mirror 277 similarly meets 261, 273, 276, 309, 341 and 405. In each case at least five of those six must disappear as well as 338.

| Additional tip pair | Complete list of 34-edge indices | Returns attainable with the corresponding 187-edge opposite occupation unchanged |
| --- | --- | --- |
| 26, 88 | 1449, 1451, 1453, 1455, 1544, 1591, 1673 | 1673 |
| 88, 122 | 2834, 2835, 2836, 2837, 2856, 2857, 2858 | 2858 |

All fourteen returns admit no one-site native extension. At 1544 and 1591, the only conflicts with the 187-edge opposite occupation for 1673 are mirror 276 and mirror 263, respectively. At 2856 and 2857, the only conflicts with the 187-edge opposite occupation for 2858 are mirror 359 and mirror 372, respectively. The coverage audit checks both seven-placement groups independently of the 128 placements with tip 82.

## Proposed next placements

Among nonextendable alternatives retaining the archived tip 26 or 122, exclude the checked partners 82 and 88 and retain all compulsory crossing mirrors already present in the respective parent. Minimise the old omissions required by interior mirrors and the degree of the new far crossing, then the interior-mirror omissions alone and then the number of native sites replaced. The first choices from 245 and 1227 are 1695 with tips 26 and 69, and 2159 with tips 69 and 122. Each changes five native sites and forces the omission of 328 and 338. The mirror of new tip 69 is 325. The old far neighbours are 341 and 357 at 1695, and 261 and 341 at 2159. At most one of these horizontal contacts can remain, since the native crossing at 69 is compulsory.

Both placements attain 179 edges. Delete 328, 338 and 341 after substituting the longer return. One connected component of the remaining selected set contains all 99 native sites and both pairs of compulsory opposite crossings. Taking this component gives the checked 180-vertex path. Each saved order passed all 16,110 unordered pair comparisons. These two native placements lie outside the 142 cases covered above. [179 edges at 1695](proposed-1695.json) · [179 edges at 2159](proposed-2159.json) · [Ranking details](next-ports.json)
