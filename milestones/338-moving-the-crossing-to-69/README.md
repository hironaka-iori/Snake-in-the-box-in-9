# Round 338. Moving the longer crossing to 69

**The two 179-edge starting paths each extend after reconstruction to an exact maximum of 184. All 168 placements with the new tip 69 exclude 192 and above.** The unrestricted bounds remain $191\le a(9)\le230$. [Collaborator results and hypotheses](sources/README.md)

## Constructions

Keep exactly the two marked native arms with tips 42 and 36, and 201 and 133, the unique 13-edge return with tips 161 and 178, and a [catalogued 34-edge return](../336-removing-the-native-extension/next/paths-34.json.gz) with tip 69. The arms have 13 and 35 edges respectively. Site 193 is absent. The two designated returns are nonterminal, so they cross at both tips. Choose any opposite vertices, ordering and orientations and allow both ends to move. Indices start at zero.

| Placement | Other tip | 189-edge parent before the change | Start | Fewest omissions at 183 | Fewest omissions at 184 |
|---|---:|---|---|---|---|
| 1695 | 26 | [245](../334-rebuilding-all-long-returns/near/witness-189-13-34-archive-245.json) | [179](../337-shortening-the-longer-return/geometry/proposed-1695.json) | [10](witness-183-990819b5e6d4.json) | [20](witness-184-44c8d7c0534c.json) |
| 2159 | 122 | [1227](../334-rebuilding-all-long-returns/near/witness-189-13-34-archive-1227.json) | [179](../337-shortening-the-longer-return/geometry/proposed-2159.json) | [10](witness-183-ee34f3c08071.json) | [19](witness-184-d2e2012fedaf.json) |

Both 184-edge constructions have 95 native edges, eight crossings and 81 other edges. The successive opposite runs have lengths 5, 25, 18, 9 and 24 at 1695, and 9, 2, 25, 12 and 33 at 2159. Each order uses 185 distinct vertices. All 17,020 pairs in each order have Hamming distance one precisely at consecutive positions. [Independent verification and lower-dimensional comparison](geometry/README.md)

## Upper bounds at fixed placements

Rooted enumeration at 69 gives 168 different placements with 23 choices of second tip. The eight with second tip 82 already have upper bound 189 by [Round 337](../337-shortening-the-longer-return/README.md). For the other 160 choices the [26 decisions at 192](results.json) group placements by tip pair. All use the [free opposite-facet model](../332-escaping-the-native-exchange-component/target/model.py), with a choice of native occupation, compulsory mirrors of the return tips, no mirrors of native interiors, two ends of degree one and all other selected vertices of degree two. A disconnected cycle cannot be part of a valid path, so each recorded cycle cut excludes only invalid selections. A snake of at least 192 edges has at least 193 vertices and at least 96 of each parity. The 99 native vertices include 49 even and 50 odd, requiring at least 94 opposite sites, including 47 even and 46 odd in the nine-cube.

For each marked placement there are also refutations at thresholds 188, 186 and 185. At threshold 185 the total must be at least 186 with at least 93 of each parity. All these necessary conditions continue to hold for greater lengths, even when truncating the path would lose a required run. The maximum over the full group of 168 is between 184 and 191. The sharp result of 184 concerns only the two specified placements. [Coverage by index](geometry/coverage.json)

## Cost of replacing the crossing

Count the old opposite sites absent from a candidate, allowing any number of insertions. The mirror 325 of the new tip is compulsory. The old sites 328 and 338 now mirror native interiors. At 325 there is room for at most one of the old neighbours 341 and 357 for parent 245, or 261 and 341 for parent 1227. Partition deletions by the first missing neighbour in increasing order. For a budget of six, choose at most three further omissions while retaining the four crossings. [Direct enumeration](omissions.py) gives 194,223 cases per parent. Even allowing every individually legal insertion, each case has an isolated retained vertex or more than two forced ends. [Counts](omissions.json)

For the sharp bounds, [count](distance.py) every unavailable old site and each missing available old site. At most nine omissions leave at least 82 of the 91 old sites and hence force at least 180 edges. Both cases are refuted at 180. Ten omissions and four insertions suffice for 183. At 184, allowing up to 19 omissions at 1695 or 18 at 2159 still gives a refutation. The two attaining paths use respectively 20 and 19 omissions with 15 and 14 insertions. The [distance decisions](distance/results.json) include weaker intermediate budgets and four successful decisions. One of the orders occurs twice.

## Reproduction and next construction

From the repository root, run the following separately under the project resource limits. The first two commands reconstruct every formula, including cycle cuts and the extra omission bounds where applicable, and replay the compact proofs. The inventories link these to the original checked LRAT additions by formula digest and addition count. [32 unrestricted-opposite proofs](compact.json) · [13 proofs with omission bounds](distance/compact.json)

~~~powershell
$folder = 'milestones/338-moving-the-crossing-to-69'
$guard = 'milestones/326-rebuilding-two-connectors/guard.py'
python -B $guard --folder $folder bounded publish --replay
python -B $guard --folder $folder bounded distance_proofs --replay
python -B "$folder/geometry/verify.py" --complete
python -B "$folder/geometry/independent.py"
~~~

Continue with the two 182-edge constructions at [225](geometry/bridged-225.json) and [1687](geometry/bridged-1687.json). They keep the other tip at 122 or 26 and change 69 to 1 or 97. Rebuild all opposite connections and both ends for the ten longer returns in each group. [Papers and compilation records](manuscripts.json)
