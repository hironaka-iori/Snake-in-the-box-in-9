# Recutting 188-edge parents

The starting catalogue is the fixed point of two-facet joining and recutting with a minimum of 189 edges. It contains 22,526 occupied facet shapes. The experiment lowers the minimum to 188 for one generation, then tests whether a new facet allows a return to 189, 190, 191 or 192 edges.

The harvest retains distinct 188-edge joins of two shapes from the fixed point. Each candidate is checked against the stated coordinate permutation, translation and both source facets, as well as the actual cube adjacencies. The first sample omits consecutive 188-edge windows of known longer parents. A complete sweep may include these windows. All eighteen facets of each retained path are compared with the starting catalogue. The saved source identifies the parent, coordinate and side of every new shape.

For the return, add the newly obtained shapes to the fixed point and examine each admissible pair with at least one new member. This permits two new facets in the same path. An induced 190- or 191-edge snake obtained this way is outside the original archive, because every facet of each archived snake already lies in the starting catalogue. The 192-edge search also admits greater lengths. Independently of rejoining, the harvest enumerates every extension of at most four edges at the two endpoints of each 188-edge parent.

Source ranges refer to the ordered forest index used in the join enumerator. A positive harvest limit gives a sample. A complete source-range census uses a limit of zero. The ledger records whether each search exhausted its specified range. [Driver](run.py)

## A new 189-edge path beyond the fixed point

The first 64 distinct 188-edge joins provided 437 new facet shapes. Parent 1, cut in coordinate 4 on side 0, supplied shape 22543 in the expanded catalogue. Joining this shape with shape 7544 from the fixed point produced a 189-edge snake. Its new facet establishes that it lies outside the fixed point. Thus a single intermediate 188-edge parent suffices to reach a further 189-edge shape. The recorded coordinate numbers and indices start at zero. [188-edge parent and its facets](parents-0-22526-64.json) · [Returned 189-edge path and isometry](return-189-0-22963-1.json)

The complete immediate search at 192 edges considered 81,328 maps aligning the crossing sets. None gave exactly the prescribed crossings. The complete immediate search at 190 edges considered 7,039,925 such maps, one had exactly the prescribed crossings, and none formed a single induced path. Direct endpoint growth from the 64 shorter parents also produced no shape outside the old 189-edge fixed point or the known 190- and 191-edge archives. [192-edge census](return-192-0-22963-0.json) · [190-edge census](return-190-0-22963-1.json)

The complete 189-edge census obtained exactly one new path shape. Neither end of this path admits a single addition. The same holds for all 64 sampled 188-edge parents. For each tip, the count examines every unoccupied cube neighbour and retains it precisely when it touches the original path only at that tip. [Complete 189-edge census and ordered witness](return-189-0-22963-0.json)

The new 189-edge path added ten further transverse facets, giving a catalogue of 22,973 shapes. Each of the ten was tried against the full catalogue, including the other new shapes. The complete census counted 1,399 maps aligning the prospective crossing sites at 190 edges and 940 at 192 edges. None gave exactly the required crossing set. The path establishes that an intermediate 188-edge parent enlarges the 189-edge fixed point. [Ten further facets](recut-189-22963.json) · [Second 190-edge census](ascend-190-0-22973-0.json) · [Second 192-edge census](ascend-192-0-22973-0.json)
