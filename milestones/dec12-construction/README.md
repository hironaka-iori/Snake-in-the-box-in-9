# Extending one parity class of a nine-cube snake

A snake is an induced path. Length counts edges. The [191-edge archive](../../work/bank9.json) contains 131 shapes up to cube isometry and reversal. Each has 96 even and 96 odd vertices.

## All closest placements of two records

**For every pair of distinct archived 191-edge shapes, place them to share as many vertices as possible. Every snake containing their entire intersection has at most 191 edges. Every equality case has an archived shape.** This covers all ties. Both donors attain the bound. The order, both global ends and all other cube sites are free, including any number of sites outside the union.

| Pair of groups | Unordered pairs | Closest placements | Greatest overlap for each pair |
|---|---:|---:|---:|
| Both from records 0–126 | 8,001 | 11,724 | 177–191 |
| Both from records 127–130 | 6 | 6 | 188–191 |
| One from each group | 508 | 839 | 125–130 |
| Total | 8,515 | 12,569 | |

In the [six closest cross-group placements](../312-lifting-a-donor-interval/cross-family/README.md) the common set has 130 vertices. Keeping these 130 sites leaves exactly two labelled 191-edge paths at pairs (4, 129) and (4, 130), and three at each pair of record 24 with 127, 128, 129 or 130. Orders are counted up to reversal. No restriction on new vertices is needed.

The [alignment enumeration](align.cpp) fixes the first donor and tries all 9! coordinate permutations and 512 translations of the second. To batch comparisons, pretranslate several donors and take their union. The overlap of two unions bounds every member-pair overlap in that placement. Pretranslating either donor permutes the set of relative placements, and the code undoes both translations when recording a map. For the two within-group searches it keeps overlaps of at least 165 and for the cross-group search at least 125. These thresholds are safe because every pair has an attaining map at or above the corresponding threshold. All ties at the greatest value are saved.

The [driver](nearest.py) checks every recorded map on the original labelled vertices. For the 508 cross-group pairs, all maxima and numbers of attaining maps agree with the [earlier independent enumeration](../311-changing-a-parity-class/parity/separation/README.md). If an intersection contains 92 or more sites of one colour it is covered by the theorem below. Among the other placements there are 750 distinct labelled intersections, of which 430 are minimal by inclusion. It suffices to check these 430 because a completion containing a larger intersection contains a minimal one. The [direct cube calculation](crosscheck.py) recovered 3,686 labelled 191-edge orders over these cases. Every one is archived. [All pair counts and outcome digests](nearest.json)

## Distance from every archived record

**Keeping any 92 sites of one colour of any archived 191-edge snake forces a maximum of 191 edges. Every path attaining that maximum is itself archived up to cube isometry and reversal.** The result holds in every placement of the donor, for either colour. Each donor attains equality.

Consequently every longer snake omits at least five sites of each colour of every placed donor. A 192-edge snake must use at least eleven vertices outside any such donor and differ from it at no fewer than 21 sites, counting both insertions and omissions.

| Exact omissions | Choices over 86 classes | Labelled 191-edge paths | Record pairs within the omission count on one colour |
|---:|---:|---:|---:|
| 0 | 86 | 349 | 898 |
| 1 | 8,256 | 1,822 | 3,237 |
| 2 | 392,160 | 4,695 | 6,026 |
| 3 | 12,287,680 | 5,871 | 7,637 |
| 4 | 285,688,560 | 5,957 | 7,971 |

The last column counts pairs in some relative placement at or below the indicated omission count. The path column counts labelled paths once per representative and exact omission case, identifying reversal. An order recovered from two different representatives contributes twice. The [census](parity.json) includes the exact distribution of greatest total overlap from 183 sites upward. The [previous census](../311-changing-a-parity-class/parity/README.md) established the length bound through three omissions and archive membership through two.

## Common sites of two donor colours

Use the coordinates in the archive itself. Extract the 145 distinct labelled sets of one colour and intersect every pair of different sets. **For all 236 distinct intersections of size at least 78 the maximum length is 191.** Every path attaining equality has an archived shape. All other cube sites are free, including vertices belonging to neither donor. The result transports to the image of any of these intersections under a common isometry of both donors.

The [intersection census](intersections.json) covers all nine cases left undecided by the earlier search between 83 and 92 sites, as well as 28 new intersections of sizes 78 through 80. Across the 236 sets it recovered 9,838 labelled orders, counting each appearance under a different required set separately.

## What counts as a completion

Fix any set A on one colour, contained in one of the archived paths. A completion may change the order, both ends and every vertex outside A. For the single-donor census one also forbids the chosen omissions from the donor colour. For an intersection of two donor colours there are no forbidden vertices.

A 191-edge completion has 96 sites of the chosen colour. Exactly one of these is a global endpoint. In looking for a longer completion it suffices to search those with both endpoints in A. Indeed, choose a shortest completion of length at least 192. If one of its endpoints lies outside A, delete it. A result of length at least 192 contradicts minimality. A result of length 191 belongs to the archive by the equality census for the same A and forbidden set. Every archived shape is unextendible at both ends, as checked by trying each of its nine neighbours. This contradicts the deleted step. Consequently the longer case to be searched has at least 97 sites on the chosen colour, with both endpoints among the mandatory sites.

This argument uses both the equality classification and the independent endpoint check.

## Extending a partial colour set

Let T contain A and any sites added so far, all on one colour. An opposite-colour vertex is a label. A label seeing more than two sites of T is unusable. A label seeing exactly two sites can only join this pair. A label seeing exactly one can contribute one incidence at that site. For each x in T let its capacity be the number of its singleton labels plus the number of **distinct** other sites joined to x by pair labels. Two labels for the same pair cannot both be used because their four vertices form a square.

Capacity bounds the eventual degree and never increases as T grows. A singleton label may turn into a pair label and a pair label may disappear. If a site has capacity zero, or more than two have capacity one, no completion is possible. Each capacity-one site must be a global endpoint. [Earlier formulation](../310-recombining-missing-face-snakes/parity/README.md)

For each allowed addition x at the root T = A, the search uses two bounds.

1. Count the opposite neighbours of x seeing at most one site of A. This bounds the capacity of x after insertion from above.
2. Consider every opposite neighbour of x which joins a pair in A and is the only label of that pair. Adding x destroys the pair. Count each endpoint of this pair whose capacity is at most two. Every incidence counted either forces a new endpoint or makes completion impossible. Losing two incidences at the same such site is impossible.

The implementation packs the first count in the low four bits of a byte and the second count modulo 16 in the high four bits. The first is at most nine. Reducing the second modulo 16 can only weaken the bound. The optional AVX2 routine computes the same nine-neighbour sums as the scalar loop.

An addition with at most one possible contact must itself be an endpoint. So it is useful only for 191, at most once, with no other forced endpoint. Put it last in the insertion order. An addition forcing two endpoints is useful only for the longer search, so put these sites first. Search the remaining sites in increasing order. At every branch recompute the exact capacity changes at the nine affected labels, undoing each change on return. Try sets of 96 if at most one endpoint is forced, and every larger set if no *added* site is forced to be an endpoint. A branch can stop as soon as neither size target can be met with the remaining candidates. There is no prescribed maximum number of additions.

## Exact decision for a whole colour set

When T is the entire chosen colour, form a simple graph on T with one edge for each pair joined by at least one pair label. Store all the possible labels of each edge. Join an extra vertex to every site of T to close a Hamiltonian path into a cycle. A visit through the extra vertex specifies the two ends of the ordering. For 96 sites at least one end needs a singleton label. For 97 or more, no singleton label is required.

Each vertex of this augmented graph needs exactly two cycle edges. If two are already chosen, exclude the rest. If just two remain possible, choose both. Reject a contradiction, otherwise branch on taking or omitting a remaining edge. Once all edges are decided, follow the component containing the extra vertex and check that it spans. This excludes disjoint cycles.

In a spanning ordering choose one label independently per successive pair. Each label sees exactly its specified pair in T. Singleton labels at the ends see only their specified end. Different roles have disjoint label sets. Thus interleaving the chosen labels creates precisely the required induced path. Conversely every completion gives such an ordering and choices. If an end offers a singleton label, attaching one always extends the path without a chord. Two such ends at size 96 give a longer witness immediately.

The [C++ enumerator](extend.cpp) checks every unordered pair on each returned path. The [Python driver](census.py) separately reconstructs the neighbour set of every selected vertex, verifies the required overlap, and compares the transition word in both directions after renaming axes by first occurrence. This last key identifies exactly the shapes up to translation, permutation and reversal.

## Recovering overlaps in every relative placement

The [86 representative supports](../311-changing-a-parity-class/parity/classes.json) cover both colours of all 131 shapes. The driver checks each of the 262 coordinate maps and applies it to the entire donor. For a given number d of omissions, a recovered path is compared with every donor mapped to that representative. Its chosen-colour overlap is exactly 96 minus d. Any placement with that overlap can be sent to the representative by the same map. Consequently the census recovers the best total overlap at each tested one-colour overlap. Exchanging the two donors gives the same maximum, which the driver checks in every case.

After all rows up to d, the total-overlap histogram is exact beginning at 191 minus twice d. Indeed, if neither colour shared at least 96 minus d sites, the total would be at most 190 minus twice d. The histogram counts unordered pairs of different archived shapes, once per pair at its greatest overlap.

## Independent cube calculation

The second method uses one occupation variable and one endpoint variable per available cube site. A mandatory site with two mandatory neighbours excludes all further neighbours. A proposed extra site touching three mandatory sites is also impossible. In the remaining graph, impose degree one at each endpoint and degree two at every other occupied site. Exactly two endpoints are required. A path of at least 191 edges uses at least 96 sites of each colour. If both endpoints are on a given colour it uses at least 97 sites of that colour. The two lower bounds for a colour with e endpoints are therefore 96 and 95 plus e.

A solution of the degree constraints consists of an open path and possibly disjoint cycles. A connected induced path cannot contain all vertices of any such cycle, so exclude each cycle and solve again. A connected solution is checked on the original cube and compared with the archive. Each archived solution can be excluded by forbidding its vertex set because it is unextendible at both ends. Continue to exhaustion.

## Replay

Run from this directory with a C++20 compiler and Python 3.11. The one-colour enumeration uses only the Python standard library. The closest-pair calculation and the independent check also need python-sat. Use the desired CPU count with `--workers`. Compiling with `-DSCALAR_ONLY` selects the scalar neighbour sums.

```sh
c++ -std=c++20 -O3 -march=native extend.cpp -o extend
python -B census.py ./extend --through 4 --workers 4 --check parity.json
python -B census.py ./extend --common-min 78 --workers 4 --check intersections.json
c++ -std=c++20 -O3 -march=native align.cpp -o align
python -B nearest.py ./align --check nearest.json
python -B crosscheck.py ./extend
```

On Windows use `extend.exe` and `align.exe` as the executable names. For a short replay, use `--through 2` or `--common-min 83` with the corresponding check file.

The [independent check](crosscheck.py) selects one required set per representative by removing zero through six sites and making those sites available again. It solves directly for the occupied vertices and endpoints of the cube using MiniCard, removing disconnected cycles as they occur. Each resulting path is blocked and solving continues to exhaustion. All 86 cases returned the same labelled vertex sets as the extension algorithm, with [368 paths across the cases](control.json).
