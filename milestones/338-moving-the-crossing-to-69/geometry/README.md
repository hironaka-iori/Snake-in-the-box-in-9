# The change of crossing at 69

## Exact calculations

[verify.py](verify.py) starts at 69 and extends the path in the 59-site region. After a step it removes every other neighbour of the old tip from further consideration. This enumerates every induced path from 69 once. The 168 resulting paths of 34 edges match exactly the catalogue entries with that tip. It independently constructs the native union, its four components, their tips, the colours and available opposite sites. [Coverage](coverage.json) lists the 23 groups, formula sizes, proof references, inherited decision for partner 82 and all seven ordered checks, including the two starting paths. Each pair of positions is checked for adjacency in both directions of the equivalence.

[independent.py](independent.py) reconstructs the parent sets for the two marked placements and accounts for the extra counting constraints in every decision with bounded omissions. It also verifies the sixteen new orders from changing a crossing and the four orders close to the 184-edge constructions. [Records and opposite changes](independent.json)

[partner_masks.py](partner_masks.py) finds 116 placements with no immediate extension to 35 edges in the region, 46 with one, four with two and two with three. For each possible extension at a crossing the corresponding new opposite site is forbidden at 192 by the [square argument](../../336-removing-the-native-extension/next/README.md). For each fixed partner the [two tables](masks.json.gz) give prohibited sites and minimal sets that cannot all be used, first without this restriction and then with it. Labels here are projected into the native facet. The sets are the minimal hitting sets of the alternatives' unavailable sites within their union of available sites. The second dual recovers the inclusion-minimal unavailable sets. The 192-edge refutations do not require this extra restriction.

[transfer.py](transfer.py) uses the [opposite repair enumeration](../../334-rebuilding-all-long-returns/near/repair.py) with at most two omissions from each of the two 86-site opposite sets and from their reflected images. It permits unrestricted insertions, all 168 native alternatives and lengths at least 184. The [four surviving orders](transfers.json) comprise the original two and two more at 1695. One exchanges 480 for 464, the other exchanges 355 and 480 for 352 and 464. Neither reflected input yields a path. Reflection here defines an input set only. The hypotheses for transferring a whole realisation by symmetry do not hold since both unreflected paths contain 389.

## A six-dimensional comparison

[small.py](small.py) enumerates completions by the [six-cube method](../../335-changing-the-short-return/comparison/six.py). The original native runs are $(1,3,7,15,13)$, $(21,53,37)$ and $(27,25,57,41,43)$. The first and third runs are nonterminal. For each of fourteen replacement runs of length three in place of the third, take each of the 28 original extremisers as a parent. Let $b$ be the maximum with the replacement and compare the minimum omissions from the opposite parent set at thresholds $b-1$ and $b$.

| $b$ | No increase | One more | Two more | Three more |
|---|---:|---:|---:|---:|
| 24 | 180 | 60 | 36 | 4 |
| 26 | 112 | 0 | 0 | 0 |

In [example 24](small.json), parent 20 and replacement 0, omitting 26 and 60 suffices at 23. At 24 the displayed path omits 18, 26, 28, 46 and 50. Every attaining order omits at least five sites. The observation suggested allowing many more deletions when improving 183 to 184 in nine dimensions.

## New starting paths

The exploratory [interval search](bridges.py) used [4,367 components](intervals.json.gz) and found no order of 180 edges or more. [Joining two surviving pieces](joins.py) instead allowed paths to be trimmed and connected through new opposite vertices. The search used eight donors, a deletion parameter of five and a limit of 500 states per connecting search. The sixteen saved orders are lower bounds only.

The [182-edge order at 225](bridged-225.json) replaces opposite sites 273, 332 and 334 by 324 in the construction at 2159. The [182-edge order at 1687](bridged-1687.json) replaces 339, 347, 354, 355 and 467 by 323, 341 and 349 in the construction at 1695. The two tip pairs are exchanged by complementing and interchanging coordinates 5 and 6. Their individual placements correspond to 1696 and 254 respectively under this map. Rebuild independently at each placement.
