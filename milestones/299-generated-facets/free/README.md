# Exact maxima for 53 generated facets

Fix an occupied facet of $Q_9$ to one of the 264 new shapes obtained from the first 64 generated 189-edge parents in Round 298. The opposite facet is free. For **53 shapes the maximum is exactly 189 edges**. Two further shapes have maximum between 189 and 191 edges inclusive. These bounds apply to all placements of the fixed shape under a cube isometry. Each isometry of a facet extends to the whole cube by applying it on both sides. [Shape catalogue](../../298-facet-reconstruction/join/descent.json) · [189-edge parent paths](../../298-facet-reconstruction/join/extended-189-harvest64.json)

| Best certified conclusion for a shape | Distinct shapes | Labelled occurrences among the original 64 parents |
|---|---:|---:|
| Maximum exactly 189 | 53 | 69 |
| Maximum between 189 and 191, with 190 and 191 unresolved | 2 | 2 |
| The 192-edge threshold remains open | 209 | 355 |
| Total | 264 | 426 |

Every shape has a 189-edge witness in its source parent. The search at threshold 190 excluded 53 shapes. Its search trees contain 301,931 nodes. The separate search at threshold 192 excluded 42 shapes, with 82,534 nodes. Forty of those shapes occur in both lists. The other two are classes 54 and 58, using the zero-based position in the catalogue. Excluding all paths of at least 190 edges also excludes every path of at least 192 edges, giving $53+42-40=55$ distinct exclusions at 192. The remaining 209 shapes were searched to a node limit. [190-edge decisions](free-190.jsonl) · [190-edge replay](free-190-audit.json) · [192-edge decisions](free-192.jsonl) · [192-edge replay](free-192-audit.json)

## What the certificates establish

For an edge threshold $T$, a candidate must occupy **at least** $T+1$ vertices. The checker fixes every vertex of the source facet as occupied or absent according to the recorded parent. At the root every other vertex is undecided. The opposite facet has no specified endpoints, visiting order or overlaps with the parent. The parent occupancy on this side guides branching. [Search implementation](../../298-facet-reconstruction/endpoint/EndpointSearch.cs) · [Independent checker](../../297-bridge-48/patch_audit.cs)

Each branch names an undecided vertex and covers both possibilities, selected and absent. A leaf requires a contradiction. Degree above two, a compulsory cycle, excess forced endpoints, and disconnected compulsory vertices can all rule out a path. For the size bound, if $e$ even vertices and $o$ odd vertices remain possible, alternation gives at most $\min(e+o,2\min(e,o)+1)$ occupied vertices. This bound eliminates a branch when it falls strictly below $T+1$. Conversely, a connected acyclic selection of maximum degree two is accepted as soon as it reaches $T+1$ vertices, regardless of how many additional vertices remain undecided. Thus an exclusion rules out every longer path with this fixed facet as well. The checker independently reconstructed the full nine-dimensional graph and replayed both sets of binary trees. [Search and replay driver](run.py)

The 53 classes of exact maximum 189, in catalogue order, are

```text
1 12 13 14 18 19 22 25 28 33 40 46 47 59 64 70 85 89 99 102 114 116
124 136 141 145 147 150 153 156 157 159 166 171 172 178 179 182 191 193
198 204 211 217 224 229 235 240 244 245 252 260 262
```

To replay the saved trees under the project resource guard, run each command from the repository root.

```powershell
python -B milestones/256-two-exchange-parents/run.py milestones/299-generated-facets/free/run.py --target 190 --audit
python -B milestones/256-two-exchange-parents/run.py milestones/299-generated-facets/free/run.py --target 192 --audit
```
