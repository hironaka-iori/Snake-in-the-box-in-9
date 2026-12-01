# The complete 189-edge facet closure

Start with the 1,042 archived 190-edge snakes and 131 archived 191-edge snakes in the nine-dimensional cube. A construction step takes one occupied coordinate facet from each of two previously available snakes. It places them in opposite halves of the cube under any relative eight-dimensional cube isometry. The result is accepted if their union induces a path. Either parent can be used twice. A shape identifies paths under coordinate permutations, bit flips and reversal.

**Theorem.** Allow any number of construction steps, requiring each resulting path to have at least 189 edges. Exactly 3,789 snake shapes are reachable. There are 2,616 at length 189, the original 1,042 at length 190 and the original 131 at length 191. In particular, constructing a 192-edge snake from these donors by facet joins requires an intermediate with **at most 188 edges**.

**Proof.** Start with the 8,278 occupied facet shapes of the archived donors. At each stage, enumerate all relative placements of every new facet against every older or new partner. Keep every new induced path with at least 189 edges and cut it in all nine directions. Pairs that contain only older facets have already been exhausted. Each saved path carries the two source facets, coordinate permutation and translation. Thus every added shape is reachable. Conversely, induction over a construction tree places every reachable snake in these lists once the catalogue is closed.

| Generation | Facet shapes available before joining | New 189-edge paths | New facet shapes after cutting |
|---:|---:|---:|---:|
| 1 | 8,278 | 912 | 4,640 |
| 2 | 12,918 | 468 | 2,580 |
| 3 | 15,498 | 362 | 1,980 |
| 4 | 17,478 | 611 | 3,641 |
| 5 | 21,119 | 240 | 1,308 |
| 6 | 22,427 | 23 | 99 |
| 7 | 22,526 | 0 | 0 |

No generation introduced a new path of 190 edges or more. In generation seven every remaining pair was exhausted without adding a facet. Repeating the operation therefore leaves the set unchanged. The 191-edge donors witness the exact maximum for this class. More generally, for a snake of at least 189 edges, the following are equivalent.

1. The snake belongs to the 3,789 reachable shapes.
2. Some coordinate split has both occupied facets in the final catalogue.
3. Every coordinate split has both occupied facets in the final catalogue.

Indeed, any split as in condition 2 gives a join in the final census, and every split of a reachable snake was included in building the catalogue. For a snake of at least 190 edges, this recognises precisely the original archive. [Second-generation paths](g2-joins-189-0-12918-100000.json) · [Later paths and facet placements](generations) · [Iteration procedure](iterate.py)

The restriction on intermediate lengths matters even though the operation itself is universal when sufficiently short intermediates are allowed. Given any snake with at least two edges, choose a coordinate in which its endpoints differ. Delete the first endpoint to get one parent and the last to get the other. Each parent supplies the whole target facet on the side away from its deleted endpoint. Joining these two facets recovers the target. Repeating the argument reduces the leaves to single edges.

A second enumeration considered every pair from the final 22,526-shape catalogue directly. At the 189-edge threshold it counted 4,965,545,535 relative placements matching the crossing sets, 52,740 placements with precisely those contacts, and 38,568 connected paths. Their 3,789 shapes agree with the complete iterative enumeration. [Independent census and one literal witness per shape](audit/closure-census-7.json) · [Generation totals](conclusions.json) · [Independent verification of all 68,202 facet occurrences and first generations](audit/fixed-point.json)

## Complete finite census

For a proposed pair of facets, crossing vertices must receive the missing path degrees after the two global endpoints have been specified. The enumeration covers both endpoints in one facet and one endpoint in each. For every relative isometry mapping one proposed crossing set onto the other, count all actual overlaps of the occupied sites. Each additional overlap creates an unwanted inter-facet edge. A placement with exactly the required contacts gives a path precisely when the resulting graph is connected. Counts below refer to the enumeration's orientation convention, with both endpoints on one side distinguished from the one-endpoint-per-side case.

| Facets allowed | Minimum edges | Isometries aligning the crossings | Placements with exactly those contacts | Connected paths |
|---|---:|---:|---:|---:|
| Original facets only | 189 | 2,294,490,661 | 19,438 | 14,363 |
| At least one added facet, partner from the expanded catalogue | 190 | 302,449,866 | 414 | 0 |
| At least one added facet, partner from the expanded catalogue | 192 | 4,893,450 | 0 | 0 |

Of the 14,363 placements in the first row, 12,382 were already accounted for at 190 or above. The other 1,981 placements give the 912 distinct parents. Nine exhaustive source intervals cover the 8,278 original shapes. The earlier 64 are included in the total. [Parent enumeration](recombine.py) · [Independent parent comparison](audit/parents-189.json) · [Added facet catalogue with source placements](new.json) · [Geometric catalogue audit](audit/catalogue.json) · [190-edge enumeration](return/return-5969218bb0bb-6fa818e2c376f948-190-primary.json) · [Independent 190-edge census](return/return-5969218bb0bb-6fa818e2c376f948-190-independent.json) · [Independent 192-edge census](audit/census-192.json)

## Which 189-edge parents can grow at an end?

Every legal one-vertex extension at either end was tried, followed by every legal second and third extension. Adding a vertex adjacent to the chosen tip is allowed exactly when the tip is its sole neighbour on the path and the vertex is unoccupied. The procedure allows one end to grow while the other stays fixed, or both ends to grow. A longer path containing the parent as a consecutive segment must admit a first such extension. These local maxima thus concern all possible snakes containing that segment.

| Greatest length containing the entire ordered parent | Number of parent shapes |
|---|---:|
| 189 | 183 |
| 190 | 541 |
| 191 | 188 |

All 782 distinct 190-edge extensions and all 131 distinct 191-edge extensions belong to the archive. Exactly 729 of the 912 parents occur as contiguous windows of an archived donor. The remaining 183 cannot occur as contiguous windows of any longer snake. An independent implementation reconstructed all 912 parents from their facet placements and enumerated their tails in a fixed left-then-right order. [Growth rule and classification](extensions.py) · [Counts and source examples](extensions.json) · [Independent endpoint census and individual archive maps](audit/extension-replay.json)

**Recognition from a shorter segment.** A snake of at least 191 edges is an archived 191-edge shape if and only if it contains a contiguous 189-edge segment whose two occupied facets in some coordinate direction both belong to the original 8,278-shape catalogue. Indeed, such a segment is one of the 912, and the endpoint enumeration above identifies all its extensions. Conversely, all 131 archived 191-edge shapes were reached by extending such a segment. At exactly 190 edges the same criterion recognises 782 shapes.

The stronger criterion uses the full 22,526-pattern catalogue. Of **all 2,616** reachable 189-edge parents, the exact maximum containing the entire segment is 189 for 1,434, 190 for 832 and 191 for 350. Their extensions give exactly 807 distinct archived 190-edge shapes and all 131 archived 191-edge shapes. Thus a snake of at least 191 edges is an archived 191 if and only if some 189-edge window has both halves of some coordinate split in the final catalogue. [Complete endpoint enumeration](closure-extensions.json) · [Independent full replay](audit/closed-endpoints.json)

This gives a necessary condition on every 192-edge snake, irrespective of how it is constructed. It has four consecutive segments of length 189. For **each** segment and **each** of the nine coordinate directions, at least one of the two occupied halves must be absent from the **final 22,526-pattern catalogue**. All 36 conditions must hold.

## Recognising a possible 192-edge construction at 190

In any even-length snake with at least two edges, let the counts of legal one-vertex additions at its left and right ends be $l$ and $r$. Exactly $lr$ paths extend it by one vertex at each end. Every such pair of added vertices has the same parity, so the two cannot be adjacent. They are also distinct, since each touches only its own tip on the retained path. Conversely, removing both ends of a longer path gives its unique central segment. Consequently a 192-edge snake exists if and only if a 190-edge snake has a legal addition at both ends.

The central 96-edge segment of Carlson's 98-edge snake in eight dimensions has precisely one legal addition at each end, at vertices 0 and 78 in the recorded coordinates. Among the 1,042 archived 190-edge snakes in nine dimensions, 796 have no legal tip addition, 230 have one at just one end, and 16 have two at the same end. None has an available vertex at both ends. All one-step extensions yield precisely the 131 archived 191-edge shapes. [Tip counts and ordered eight-dimensional example](tips.json)

## Allowing the entire opposite facet to vary

For 53 of the first 264 added facet shapes, fixing just that occupied facet gives exact maximum 189, with every site of the opposite facet free. Two other shapes exclude 192 and have a witnessed lower bound of 189. The remaining 209 of these initial 264 shapes have no exclusion at 192 from this search. [Class identifiers, actual search limits and independent proof replays](free/README.md)

An additional construction searched arbitrary induced paths in the union of two explicitly placed donor paths, with both endpoints free. All 14,543 sampled unions, each having between 193 and 205 vertices, exclude 192 edges after the final three cases were replayed with a larger node allowance. [Selection, bounds and per-union decisions](free/union/README.md)

## An 188-edge intermediate escapes the closure

Sixty-four 188-edge joins of closed-catalogue facets supplied 437 further facet shapes. None of these 188-edge parents was a contiguous window of a path in the closed family. Cut the second saved parent in coordinate 4, take its side with bit 0, and rejoin that facet with closed-catalogue facet 7,544. The specified relative placement yields a 189-edge snake outside all 2,616 shapes in the theorem. The highest possible intermediate floor that permits a new shape of length at least 189 outside this family is therefore **exactly 188**. Whether this floor permits a 192-edge construction remains open.

In the catalogue containing the 437 additions, every join using an addition was also checked at 190 and 192. At the 190 threshold, only one of 7,039,925 placements matching the proposed crossings had exactly those contacts, and that graph was disconnected. At the 192 threshold, all 81,328 placements introduced an additional contact. [188-edge parents and new facets](free/descent188/parents-0-22526-64.json) · [189-edge return with ordered vertices](free/descent188/return-189-0-22963-1.json) · [Independent check of all 437 additions and the specific return](audit/descent-exit.json) · [190-edge census](free/descent188/return-190-0-22963-1.json) · [192-edge census](free/descent188/return-192-0-22963-0.json)

The full return census found exactly one new 189-edge shape for this sample. Both tips of that shape are blocked. Recutting it supplies ten further facets. Pairing any of these ten with any of the 22,973 available facets gave no snake of 190 edges or more. Other 188-edge parents remain available. [Exact 189 return](free/descent188/return-189-0-22963-0.json) · [Recut and endpoint checks](free/descent188/recut-189-22963.json) · [Next join at 190](free/descent188/ascend-190-0-22973-0.json)

The verified global lower bound remains 191. The contributor's upper bound is 230 with a saved passing audit. A full independent rebuild remains outstanding. [191-edge witness](../../outputs/snake9_witness.json) · [Original construction research](https://arxiv.org/abs/2607.15270) · [Contributor's audit](https://github.com/hironaka-iori/Snake-in-the-box-in-9/blob/3f1316a16c2950387cfbe82376d0d29cfe14cafb/milestones/37-230-feasibility/audit230/final-audit.txt)

Theorem 37.20, Corollary 37.21 and Proposition 37.22 appear on PDF pages 197, 198 and 199 of the [full research paper](../../paper/pdf/snake9_research.pdf#page=197). The [short explanation](../../paper/pdf/snake9_frontier_explanation.pdf#page=32) gives the argument on PDF pages 32–33. [Build and pagination verification](manuscripts.json)

## Reproduction

The saved [source intervals and numerical reconciliation](conclusions.json) identify the nine complete first-generation scans. For subsequent generations, the following commands run from the repository root under the existing memory limits.

~~~powershell
$guard = 'milestones/256-two-exchange-parents/run.py'
$round = 'milestones/299-generated-facets'
python -B $guard "$round/recombine.py" search --target 189 --generation 2 --limit 100000
python -B $guard "$round/recombine.py" second
python -B $guard "$round/iterate.py" --levels 7
python -B $guard "$round/audit/closure.py" --level 7
python -B $guard "$round/conclusions.py"
~~~

The iteration resumes from completed generation files. An independent closure census enumerates pairs from the entire final catalogue in one calculation. Derivation witnesses, endpoint enumerations and finite search trees have separate records in their respective folders.
