# Full-cube paths containing fixed vertices

Start from the changed 191-edge witness for donor 190-156 on coordinate 2, recorded as seed 9 in [Round 290](../../290-releasing-a-projected-site/seeds.json). Its contracted projection has 162 sites. At each of the 81 sites of a chosen index parity, retain the first full-cube vertex visited there. Also retain the first vertex visited at the missing endpoint site. These 82 actual vertices form the required set \(A\). A candidate snake must contain all of \(A\). Its endpoints, length, order of visits and crossings are free. A loss budget \(k\), when specified, permits omission of at most \(k\) vertices of the entire original 192-vertex witness.

## Reduction to vertex selection

For an unpinned vertex \(v\), let \(h(v)\) be its number of cube neighbours in \(A\). If \(h(v)>2\), no path through \(A\) can contain \(v\). If \(h(v)=2\), then selecting \(v\) makes it the only intermediate vertex between its two anchor neighbours. If \(h(v)=1\), at most one of its non-anchor neighbours can be selected. Thus a gap with at least three interior vertices starts and ends with one-contact vertices. All intervening vertices belong to one connected component of the subgraph on \(h=0\). Different gaps can pass through the same component, subject to disjointness and absence of extra adjacencies.

| Retained index parity | Edges inside \(A\) | \(h=0\) | \(h=1\) | \(h=2\) | Sizes of components on \(h=0\) |
|---|---:|---:|---:|---:|---|
| Even | 1 | 92 | 147 | 78 | One of size 34, 27 pairs, four singletons |
| Odd | 1 | 95 | 149 | 84 | One each of sizes 13 and 11, 35 pairs, one singleton |

The calculation assigns a selection variable to every eligible unpinned vertex. It enforces degree one or two on each selected vertex, counting all cube neighbours in the selection. Exactly two vertices have degree one. The length threshold \(L\) requires at least \(L+1\) selected vertices. With a finite loss budget, if \(d\) old vertices are omitted, at least \(d+L-191\) new vertices are required. This also covers snakes longer than the threshold.

In any satisfying selection the components consist of one path and zero or more cycles, by the degree conditions. The exclusion clause for each detected cycle requires omission of at least one of its vertices. Indeed, an induced path containing all its vertices would contain all its edges. The calculation records the explicit cube vertices of each cycle and checks that they induce a connected graph of degree two before adding the clause. A reported path passes an independent comparison of the Hamming distance of every pair with their separation in the saved order. Its length, required anchors and loss budget are checked directly.

## Reproducing a calculation

From the repository root, the following command searches both choices of retained parity with four omissions allowed and 35 seconds per parity. Use `all` in place of `4` for unlimited omissions. An optional `--target L` sets the minimum edge length. The default is 192.

```powershell
python -B milestones/256-two-exchange-parents/run.py milestones/291-simultaneous-projected-detours/full-cube/anchor_set.py both 4 35
```

Each decision file records the base formula digest, the cycle cuts and the resulting formula digest. A witness record contains its full vertex sequence. An exclusion record points to the compressed LRAT proof and its independent replay. An open record means the allowance expired with no decision. Rerunning the same case incorporates its valid cycle cuts. The vertex-set formulation fixes particular full-cube face choices, whereas the projected-detour formulation in the parent folder allows these faces to change and specifies the order and permitted gap lengths. Each exclusion is limited to its stated family.

### Sparser anchor sets

The [sparse-anchor runner](sparse.py) uses the same full-cube formula. For a stride \(k\) and residue \(r\), it selects the first-visited full-cube vertices at projected indices congruent to \(r\) modulo \(k\), together with those at indices 0 and 161. The following command considers all four residues in turn. Indices refer to the original projected witness. A candidate may visit the corresponding actual vertices in any order, including as interior vertices.

```powershell
python -B milestones/256-two-exchange-parents/run.py milestones/291-simultaneous-projected-detours/full-cube/sparse.py stride 4 all 35
```

Supply `--residues 0,2` to select particular residues. Replacing `stride 4` by `indices 0,4,8,161` pins precisely those four indices. Explicit-index mode adds no endpoint automatically, so deleting an endpoint index changes the required set. Both modes save the complete projected-index list and corresponding actual cube vertices. By default the decisions and proofs are saved to `sparse/`. Use `--output-dir` to choose another location.
