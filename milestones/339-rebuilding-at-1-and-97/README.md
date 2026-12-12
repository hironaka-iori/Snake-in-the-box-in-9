# Round 339. Rebuilding at 1 and 97

**Each group has a verified 184-edge construction and a checked upper bound of 191. At placement 1687 the exact maximum is 183.** At placement 225 the maximum lies between 183 and 185. The unrestricted bounds remain $191\le a(9)\le230$.

## Starting point and scope

Keep the two native arms from 42 to 36 and 201 to 133, the unique 13-edge short return and a [34-edge longer return](../336-removing-the-native-extension/next/paths-34.json.gz). These are exactly the four native runs, with 193 absent. Both returns cross at both tips. The opposite vertices, both global ends, ordering and orientations are free. Numbering starts at zero.

| Longer tips | All placements | Marked starting path | Reconstruction |
|---|---|---|---|
| 1 and 122 | 195, 201, 224, 225, 241, 243, 253, 254, 256, 260 | [182 at 225](../338-moving-the-crossing-to-69/geometry/bridged-225.json) | [183 at 225](witness-183-760fe73bca4c.json) |
| 26 and 97 | 1489, 1496, 1498, 1603, 1612, 1614, 1685, 1687, 1696, 1698 | [182 at 1687](../338-moving-the-crossing-to-69/geometry/bridged-1687.json) | [183 at 1687](witness-183-2eba09678e60.json) |

The [184-edge construction at 1698](witness-184-eee006d33ba7.json) runs from 133 to 440 and uses 82 opposite edges in four runs. Its opposite set also works at [1614](transfer-184-1614-f203c6cad0.json). Neither 388 nor 389 occurs. The [conditional reflection](../336-removing-the-native-extension/next/README.md) therefore gives 184 at [243](transfer-184-243-a91e18a16e.json) and [241](transfer-184-241-a91e18a16e.json). Substitution keeps both crossing tips and prohibits all new native interior mirrors. Reflection applies only under the two stated absences.

## Verification

[Independent reconstruction](transfer.py) recovers the four native components and allowed opposite domains, checks each order for range and distinctness, and compares every unordered pair for Hamming distance one exactly at consecutive positions. The five original sequences and twelve transfers account for 286,399 pair comparisons. The [coverage record](coverage.json) lists every placement, length, endpoint pair and decision scope.

The [five refutations](results.json) use the [opposite-facet constraints](../332-escaping-the-native-exchange-component/target/model.py) with a selector for each native alternative. The 99 native vertices comprise 49 even and 50 odd sites. A path of at least 192 edges requires at least 94 opposite sites including 47 even and 46 odd in the full cube. One decision covers each ten-placement group. For 186 and 184 edges the corresponding total requirements are 88 and 86, and the two colours each require at least 93 and 92 vertices overall respectively. The 186 decisions cover 225 and 1687 separately and the 184 decision covers 1687. Every requirement remains necessary at greater lengths. No dynamic cycle cuts were used in these five refutations.

Both group decisions at 185 timed out. The attempt at 184 in the group with tip 1 timed out before the transfer from 1698 settled attainability. At 225 an individual attempt at 184 timed out and a further run stopped at the memory reserve. Neither is an exclusion. The [crossing restrictions](crossings.md) give consequences of the sharp bound at 1687 for placements 1603, 253 and 225.

## Combining the crossings

Keep both 1 and 97 as the new longer tips. All twenty matching longer returns allow either choice of the arm extension at 193. Given one old opposite occupation, remove all compulsory conflicts with native interiors, insert the compulsory crossing mirrors, then enumerate remaining omissions from the old occupation. With each deletion, only candidates within Hamming distance two can become individually legal. Any newly selected opposite site must be individually legal, so enumerating all subsets of the eligible sites and checking the resulting path is exhaustive. The [calculation](both.py) imposes no length threshold beyond one edge. For the two distinct opposite sets of the 184-edge orders, all 80 choices admit no path with at most four omissions, even with arbitrary insertions. There were 395,084 deletion choices after compulsory conflicts. [Detailed counts](both-184-4.json)

## Why the interior must change

Take longer placement 192 or 212 from 1 to 97. Traverse the second marked arm from 201 to 133 and go through 389, 261 and 257 to 1. After 97 use the part of the [order at 1698](witness-184-eee006d33ba7.json) from 353 through 417 inclusive. The only difference between the two columns of constructions below is whether the initial crossing into this fixed middle is through 457 to 201, or through 449 to 193 and then 201.

| Placement | Starting at 457 | Starting at 449 |
|---|---|---|
| 192 | [147 fixed](core-147-192.json), [165 after extension](ends-165-192.json) | [148 fixed](core-148-192.json), [159 after extension](ends-159-192.json) |
| 212 | [147 fixed](core-147-212.json), [165 after extension](ends-165-212.json) | [148 fixed](core-148-212.json), [159 after extension](ends-159-212.json) |

For each end individually, remove all occupied vertices and all neighbours of every other vertex in the fixed order. Choose a free opposite neighbour of the end, remove that choice and every other free neighbour of the old end, and repeat. Induction gives every induced continuation, including stopping immediately. The [enumeration](tails.py) gives [77 continuations](tails.json) from 457 with maximum length 17, and 46 from 449 with maximum length 10. The only nonempty continuations from 417 are single steps to 419 and 433. The step to 419 is compatible with a longest initial continuation in each case. The four orders in the table attain the resulting upper bounds. Distinctness and all vertex pairs were checked, including 13,695 pairs in each 165-edge order and 12,720 in each 159-edge order.

The short first connection through 389, 261 and 257 was chosen to allow a different ordering of the four native runs. Its endpoints on the native side are 133 and 1. For the next construction release this connector and the other opposite intervals. The ceilings of 165 and 159 require keeping the indicated ordered segment intact and adding opposite sites only.

## Rejoining two pieces

The [joining search](join.py) tries a different order of the existing pieces and allows a new connector. It uses the two-piece construction from Round 338, a deletion parameter of six and at most 500 states for each connecting search. It reached 170 or more at twelve placements. At [212](joined-212.json) the order from 395 to 468 has 180 edges, with 193 absent. It has 181 distinct vertices, with adjacency exactly at consecutive positions in all 16,290 pairs. The source was the [182-edge transfer at 1685](transfer-182-1685-2ed819c886.json). No exclusion follows from this limited search. By contrast the complete omission calculation also gives no order in [160 cases with the four 183-edge opposite sets](both-183-4.json) and at most four deletions. There were 987,050 deletion choices after compulsory conflicts.

## A six-cube comparison

Take the native facet below 32. A single-edge run from 4 to 20 cannot be nonterminal with both ends crossing since the four vertices would form a square. This accounts for the empty preliminary calculation. Use instead the three exact runs $(1,3,2)$, $(4,20,22)$ and $(13,29)$, requiring the first two to cross at both tips. The [enumeration](six.py) includes or omits each optional opposite vertex, prunes choices causing degree above two, and keeps connected paths. Reversal is identified. The common neighbours of 33 and 36 are 32 and 37. Site 32 touches the compulsory 34 as well. Taking 37 uses both available contacts and excludes 45. The [228 orders](six.json) split into 55 with 37 and 61, 64 with 45 and 109 with 61 but without 37. The respective maxima are 20, 21 and 21. The file gives one order per maximum and the exact counts by class.

## Replay

The [proof inventory](compact.json) records addition counts, digests and independent checker receipts. The first command below regenerates the five formulas and replays the checked proof additions. The other commands recover the initial orders, substitutions, end extensions, six-cube comparison, omission bounds and connecting search. Run one at a time from the repository root. [Manuscript receipts](manuscripts.json)

~~~powershell
$folder = 'milestones/339-rebuilding-at-1-and-97'
$guard = 'milestones/326-rebuilding-two-connectors/guard.py'
python -B $guard --folder $folder bounded publish --replay
python -B "$folder/transfer.py"
python -B "$folder/tails.py"
python -B $guard --folder $folder bounded six
python -B $guard --folder $folder bounded both 4 184
python -B $guard --folder $folder bounded both 4 183
python -B $guard --folder $folder bounded join 170
~~~

## Collaborator checkpoint

The [comparison through 5e4bc34](https://github.com/hironaka-iori/Snake-in-the-box-in-9/compare/3188299c1a9486ec05c3a4917c81e9c72ea43ab2...5e4bc34c8aee5801534e1b596d966791db7f1d91) adds one commit changing two Track B logs and the associated list of sets. The [previous report](../338-moving-the-crossing-to-69/sources/README.md) gives the exact hypotheses of Track K's releases, the theorem and the published audit. The separate upper-bound branch remains at e931afe8bea8004e014d10252b895b1d33c24169. The contributor's upper bound of 230 covers every injective sequence of nine-bit vertices in which Hamming adjacency is equivalent to being consecutive. A full independent rebuild remains open.
