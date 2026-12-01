# Round 292 · Rebuilding both ends and an interior block

Can a 191-edge snake grow if both ends and a block in the middle are released together? For each of the 131 archived shapes and each of nine placements of the block, the exact maximum is 191. The calculation fixes 128 actual cube vertices and leaves the endpoints, the connecting path and the two outer arms free. The same operation in eight dimensions reconstructs a 98-edge snake from four of eleven archived 96-edge snakes. [Full decision records and certificates](compact/)

## Which vertices must survive?

Write a representative of an archived shape as $v_0,\ldots,v_{191}$. Release the first eight and last eight vertices. Choose a start $s\in\{8,24,40,56,72,88,104,120,136\}$ and release $v_s,\ldots,v_{s+47}$. A candidate must contain every remaining vertex. It may reuse any released vertex, add vertices anywhere in the cube and choose the visiting order. Consecutive retained vertices must still be consecutive in the result because the path is induced. There is one retained run at the two extreme starts and two runs at every other start.

For all $131\cdot9=1{,}179$ choices, the original snake attains 191 and a checked certificate excludes every length of at least 192. Coordinate permutations and translations by a binary vector preserve the result. For the [changed 191-edge example](../290-releasing-a-projected-site/seeds.json), which has shape 191-9, a second calculation retains only 96 vertices. It releases twelve vertices at each end and 72 consecutive vertices starting at $12,24,\ldots,108$. All nine choices again have maximum 191. Every snake of at least 192 edges must omit at least one retained vertex in each placement. [Exact cube model](compact.py) · [Interval definitions](blocks.py)

## What the same change permits in eight dimensions

Release four vertices at each end and 24 consecutive vertices in the interior. Starts advance in steps of four from the first possible position, with the last possible start included. Each of eleven 96-edge donors and the Carlson 98-edge control gives eighteen placements.

| Seed | Placements reaching 98 | Placements excluding 98 or longer |
|---|---:|---:|
| Each of 96-15, 96-16, 96-17 and 96-901 | 18 | 0 |
| Each of 96-30, 96-49, 96-59, 96-69, 96-73, 96-99 and 96-114 | 0 | 18 |
| Carlson 98-edge control | 18 | 0 |

All 90 returned witnesses have the Carlson shape up to cube symmetry and reversal. This identifies the returned paths. Other 98-edge shapes, if any, were not excluded by these positive decisions. [Ordered witnesses and negative decisions](compact/q8-t4-w24-s4-l98.jsonl)

## Which 191-edge shapes can replace the marked example?

For each of the nine 128-vertex placements on the changed example, enumerate every image of each archive shape containing the retained vertices. Match a longest retained run in both directions, complete every possible coordinate permutation and determine the translation from one matched vertex. Check the other retained vertices for containment. The nine placements admit respectively 4, 4, 4, 33, 34, 32, 8, 4 and 6 images. Their union consists of 48 distinct vertex sets representing 29 shapes.

After these images are excluded explicitly, no placement admits a 191-edge path. Thus the 29 shapes describe every attainable record-length result across these nine placements of the marked example. The archive-wide iteration is treated in [Round 293](../293-iterated-free-block-reconstruction/README.md). [Image lists and exclusion certificates](peers/decisions/) · [Image enumeration](peers/search_peers.py)

## Verification and scope

The degree encoding selects vertices of degree one or two and requires exactly two endpoints. It imposes the target on the total selected population and uses the alternating parity of a path. A disconnected solution can include cycles. Each encountered cycle supplies a clause excluding simultaneous selection of its vertices, which would give a cycle in the induced subgraph. A surviving path witness is checked against every pair of its vertices. A negative decision records the formula digest, the cycle cuts and an independently checked LRAT certificate. [Model and decision procedure](compact.py) · [Evidence inventory procedure](summary.py)

A separate native enumeration grows a connector and both tails. It independently exhausted 329 of the 1,179 archive cases within its node allowance. The degree model resolved all 1,179. The wider native search releasing sixteen vertices at each end and an 80-vertex block on the marked example left all eight placements open. [Native enumeration](native/README.md) · [Survey decisions](surveys/)

The reviewed global interval is $191\le a(9)\le230$. The upper bound is the contributor’s theorem with a passing saved audit. An independent rebuild of its full dependency chain remains outstanding. [Contributor sources](contributor.json) · [Written-source review](review/README.md)
