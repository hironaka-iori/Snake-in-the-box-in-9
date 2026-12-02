# Recognition from fourteen consecutive edges

**Every 192-edge snake in the nine-cube must contain a 14-edge segment absent from every one of the 131 archived 191-edge snakes, up to cube isometry and reversal.** If each 14-edge segment occurs in one of the donors, the maximum length is 191 and the equality cases are exactly the 131 archived shapes. The donors for different segments may be chosen independently. Shortening a longer snake at an endpoint extends this upper bound to all lengths in the restricted family. [Complete nine-dimensional census](q9-k14.json) · [Proof of coverage](METHOD.md)

## The nine-cube

The 131 donors supply 808 directed 14-edge patterns and 729 directed 13-edge patterns after coordinate renaming. Starting from each of the 729 overlaps and imposing the exact induced-path condition at each step gives 13,703,207,143 directed paths of at least 14 edges through the target of 192. The table counts shapes up to translation and coordinate permutation. The third column additionally identifies reversal. [Disjoint starting ranges and recovered words](q9-k14/)

| Edges | Directed shapes | Shapes up to reversal | Agreement with the archive |
|---:|---:|---:|---|
| 190 | 702 | 351 | All 351 occur among the 1,042 archived 190-edge snakes. |
| 191 | 262 | 131 | All archived 191-edge snakes occur. |
| 192 | 0 | 0 | No member reaches this length. |

Even permitting arbitrary additional edges at either end, each of these 351 paths stops at 190 or 191. The 105 that stop at 190 have no extension at either end. The other 246 reach 191 and collectively recover all 131 archived 191-edge shapes. Thus each of the three consecutive 190-edge intervals in any 192-edge snake must contain a missing 14-edge segment. If just one 14-edge segment in the whole path is missing, its starting edge offset must lie between 2 and 176 inclusive, counting from zero. These are necessary conditions on every hypothetical record. [Unrestricted end growth](regrowth.json)

Of the 33 previously identified 15-edge shapes absent from the record donors but with both 14-edge truncations present, only `012034235034213` occurs in any of these 351 paths. It occurs in exactly one 190-edge shape. In the 14-edge family the maximum for a path containing that pattern is therefore 190. A path containing any of the other 32 patterns has at most 189 edges in this family. [Witness and the other 32 shapes](regrowth.json) · [Original catalogue of 33 shapes](../300-recutting-188/arms/departures-15.json)

If a 192-edge path has all of its 13-edge segments in the record donors, its missing 14-edge segment must belong to a list of exactly **84 shapes**. Each has both of its 13-edge truncations in the archive, and the endpoint pair introduces neither a repeated vertex nor a chord. The list contains 23 shapes with endpoint distance two, 48 with distance four and 13 with distance six. Of the 84 shapes, 22 occur in a 190-edge donor. Each listed shape has an ordered vertex sequence, donor positions for both truncations, and the first 190-edge donor occurrence where available. [The 84 shapes](departures-14.json)

For this 13-edge construction, place the missing segment within the central 190-edge interval. Its starting offset in the whole snake lies between 1 and 177. For each of 14 shapes an isometry exchanges its endpoints, so its offsets $i$ and $178-i$ require only one search. For each of the other 70 shapes keep all 177 offsets in the chosen canonical orientation. Thus $14\times89+70\times177=13{,}636$ marked cases cover the entire construction. Their other vertices can vary freely if the search is enlarged. A second calculation reconstructed both the 84 missing 14-edge shapes and the 33 missing 15-edge shapes by gluing pairs of shorter donor words along a shared word, checking every pair of resulting vertices. It also checked the high-length catalogue directly against every archived 190 and 191. [Independent alignment certificates and archive indices](independent-audit.json) · [Independent verification](audit.py)

## A sharp comparison in eight dimensions

Among eleven 96-edge donors, remove the three shapes that occur as entire windows of Carlson's 98-edge snake. The eight remaining donors have archive indices 30, 49, 59, 69, 73, 99, 114 and 901. For these eight donors the longest snake all of whose 18-edge windows occur has exactly 97 edges. Reducing the required window length by one recovers the known optimum of 98. The maximum in each row is attained by just one shape.

| Window length | Shapes at 96 edges | At 97 | At 98 | Greatest length |
|---:|---:|---:|---:|---:|
| 18 | 10 | 1 | 0 | 97 |
| 17 | 11 | 3 | 1 | 98 |

The enumerations cover 64,151 and 76,185 directed partial paths respectively. At length 17, just donors 99 and 901 suffice to cover every window of the optimum. This is the unique minimum pair. No one of the eight donors can cover all windows longer than ten edges. The saved comparison maps each window to its source position and orientation. [18-edge census](q8-k18-outside.json) · [17-edge census and explicit maximiser](q8-k17-outside.json) · [All donor positions and minimum covers](q8-comparison-outside.json)

The unique 97-edge maximiser for the 18-edge rule is Carlson's prefix. Of the 81 consecutive 18-edge windows in the optimum, exactly one is missing. It occupies edge offsets 80 through 97 and has directed first-use word `012314251231051324`. Its vertices in the published orientation are

$$
(95,223,207,205,204,220,212,214,150,134,132,133,149,21,85,69,68,70,78).
$$

One terminal exception therefore gives a 98-edge snake from these eight shorter donors. The nine-cube enumeration excludes this particular mechanism at the 14-edge threshold, even with a second free endpoint addition. The comparison with all eleven eight-dimensional donors gives the same 98-edge optimum when *entire 96-edge windows* must occur, and exactly three donors are then required. [Eleven-donor census](q8-k96.json) · [The three full windows](q8-comparison.json) · [Carlson's published source](https://www.ou.edu/content/dam/CoE/CS/Thesis_Dissertations/2016/Spring%2016/Carlson%20-%20Dissertation.pdf)

The nine-cube results are native finite enumerations and explicit witness checks. A path containing a missing 14-edge shape remains a construction candidate. Permitting selected missing shapes or relaxing to 13-edge windows gives the next local construction problem. [Search method and inputs](METHOD.md) · [Execution receipts](runs/)
