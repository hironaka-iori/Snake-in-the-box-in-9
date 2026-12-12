# Sharp completion bounds for the four prescribed paths

## A 34-edge return with two crossings

**The maximum is 189 edges.** Keep the [two marked native arms](../331-rebuilding-the-longer-return/census.json), of 13 and 36 vertices, and the unique 13-edge return in the smaller compartment. Choose *any* 34-edge return in the larger compartment. Require the four tips of these two returns to cross to the opposite facet. Both ends of the snake, all connectors, and any additional vertices in either facet are free.

The [eight paths attaining 189](../336-removing-the-native-extension/next/witnesses.json.gz) use four of the 3,580 long returns. [The audit](audit.py) checks each order against all pairs of its vertices. It also checks fourteen 188-edge paths. All 22 examples give satisfying assignments when the same extension model is run with the observed support fixed and the target equal to the observed length.

To recover the compartments, delete the two arms and all their neighbours in the native eight-cube. Exhausting induced paths in the components of sizes 18 and 59 gives respectively the unique 13-edge maximum and [3,580 distinct 34-edge paths](../336-removing-the-native-extension/next/paths-34.json.gz), up to reversal. The larger component also supports paths of length 35. The recurrence is the same as for [the five-face enumeration](chambers.md#why-only-17-positions-of-the-two-short-paths-matter).

Before any additions there are $13+36+14+35=98$ native vertices. The audit computes every native site still available upon saturating the interiors and the four crossing tips. The only possible attachments to the two arms are 42 next to 34, and either 193 or 73 next to 201. The alternative 73 is available only at indices 775, 1669, 2579 and 2580. The remaining sites are isolated except that 69 and 77 are adjacent at indices 190, 191, 206, 207, 210, 211, 215 and 216. A detached singleton must be a global endpoint. A detached edge needs at least one global endpoint, since crossing from both its vertices creates a square. Enforcing these necessary conditions leaves 10,620 potential native supports. The extension formulas allow every addition directly, without relying on this count.

The two tips of the longer return partition the 3,580 placements into 386 groups. Each group has an unsatisfiable formula at 190 edges, including all twenty placements with tips 1 and 97. The [ledger](results190.json) records each formula digest and solver statistics.

The 386 formulas range from 1,800 to 2,173 variables and from 13,477 to 21,932 clauses. They required no additional cycle clauses beyond the initial short cycles. The run used 116,510,568 conflicts, with 131,183,043 LRAT checks and 130,935,312 DRAT checks.

## The four classes attaining 102 native sites

Drop the two marked arms and all crossing requirements. Require just one of the [maximal four-path configurations](chambers.md) in the native facet. The [four attaining orders](witnesses72.json) and [four refutations](results72.jsonl) give the following exact maxima, even allowing additional sites on both sides.

| Representative in the 12-entry census | Maximum edges | First excluded length |
| ---: | ---: | ---: |
| 0 | 176 | 177 |
| 2 | 176 | 177 |
| 3 | 175 | 176 |
| 6 | 179 | 180 |

Thus the sharp maximum is **179 edges** when the two other paths have length sum 72. In particular any snake of at least 180 edges containing this arrangement of two short intervals and two other mutually nonadjacent paths has length sum at most 71 for the latter pair.

## How the extension formulas work

An induced path is determined up to reversal by its set of vertices. Each selected vertex has one or two selected neighbours, exactly two vertices have degree one, and no cycle occurs. Conversely, these conditions imply one path, since each component would otherwise be another path with two more ends, or a cycle.

1. **Contract prescribed paths.** For each path retain its two tips and put a virtual edge between them. Its interior vertices have both neighbours fixed. Delete the interior and every unprescribed vertex adjacent to it, including every opposite mirror of an interior vertex. Under mandatory crossing also delete the remaining native neighbours of the crossing tips and require their four opposite mirrors. The contraction preserves the degrees of surviving vertices and the existence of cycles. The prescribed paths are pairwise nonadjacent and each has at least two vertices.
2. **Group equal tips.** Within each group the labelled tip pairs agree, as do the counts of prescribed vertices of each parity. Take the union of the allowed domains and require at least one placement selector. Each true selector forbids every site outside its own domain. All virtual edges are the same throughout the group. Thus any selected domain can be expanded with its own prescribed interiors. Conversely a genuine extension can choose just its own selector.
3. **Require path degrees.** A Boolean variable $x_v$ selects site $v$. Require the tips. For each selected vertex require some neighbour and forbid every triple of selected neighbours. The end flag implies selection and forbids pairs of selected neighbours. A selected vertex with just one selected neighbour forces its end flag. A bidirectional unary totalizer fixes the number of end flags to two.
4. **Count both colours.** For a target of $m$ edges, each parity has at least $\lfloor(m+1)/2\rfloor$ sites. When $m$ is even, every parity containing an endpoint has at least one extra site above this floor. This follows by alternation, including for paths longer than the target. Count the original prescribed sites, without contracting them, and bound the omissions from the optional sites of each colour. For even $m$ add a unit of cost if any end flag of that colour is true. A forward unary totalizer suffices for each upper bound.
5. **Forbid cycles.** Emit negative clauses for cycles found by a short search up to six vertices in the contracted graph. If a model still contains a cycle, forbid its entire vertex set and solve again. Each extra cycle is in the ledger and its closing edge, other edges and distinctness are checked on replay. A path with one of these cycles would contain a cycle after contraction, which is impossible. For witnesses expand the prescribed interiors, read the order and check every unordered pair in the original nine-cube.

In a unary totalizer, position $j$ represents at least $j$ true inputs. For child counts at least $a$ and $b$ force the parent threshold $a+b$ whenever present. For the bidirectional version, parent count at least $a+b+1$ also forces at least one child above its indicated bound. Thresholds beyond the required cap can be discarded. Setting every variable to the actual threshold value satisfies these clauses. In particular any genuine extension at or above the target satisfies the full formula.

## Reproduction

Run from this directory with Python 3.11, assertions enabled. The ledger checks rebuild every DIMACS formula and compare the SHA-256 hashes. The 102-site check also validates every pair on each attaining order.

```sh
python -B audit.py --enumerate
python -B replay.py results190.json
python -B four.py 72 --replay results72.jsonl
```

For fresh refutations use CaDiCaL 2.1.2 with proof checking enabled. The [driver](solve.py) streams each formula to the solver with `--check --checkproof=3` and checks the UNSAT result and nonzero internal LRAT and DRAT checker counts. No proof files are needed. The saved counts and hashes identify the runs. Replaying with the solver checks the actual refutations.

```sh
python -B audit.py --cadical cadical
python -B replay.py results190.json --cadical cadical
python -B four.py 72 --replay results72.jsonl --cadical cadical
```

Append `--tips 1 97` to the 190-edge replay to isolate the twenty placements in the marked starting group. Append `--shard i n` to either replay to check groups numbered $i$ modulo $n$, starting at zero.
