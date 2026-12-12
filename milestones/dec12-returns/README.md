# Rebuilding the returns through 1 and 97

**The [sharp maximum is 189 edges](completion.md) across all 3,580 placements of the 34-edge return.** Keep the two marked arms and the 13-edge short return. Both returns cross at both tips. Additional native vertices and both ends are free. The twenty placements with tips 1 and 97 are included.

**Placement 212 reaches 185 edges with 42 and 193 present.** The [order from 133 to 365](record-185.json) uses the two marked arms, the 13-edge short return and the 34-edge longer return. Both returns cross at both tips. The 100 native and 86 opposite vertices form one induced path.

The [four-path census](chambers.md) gives the sharp occupancy of this type of eight-face when the two long paths are free. With both short paths fixed it is 101 vertices. Allowing all optimal short paths raises it to 102. The [102-site arrangements](completion.md#the-four-classes-attaining-102-native-sites) have sharp nine-dimensional completion maximum 179 edges.

## Releasing the connectors

The 185-edge snake starts at 133 and crosses from 193 to 449. It next visits the short return from 178 to 161, the other marked arm from 36 to 42, and the longer return from 97 to 1. Its final opposite run goes from 257 to 365. In particular the earlier connector through 389, 261 and 257 has been released.

The [conditional reflection](../336-removing-the-native-extension/next/README.md#conditional-reflection-of-the-tip-pairs) also works with the extension at 193 in this order. Swap coordinates 5 and 6 and complement both, numbering from bit 0. The image of the longer return is placement 197. The reflection fixes 193 and 449, and none of 388, 389, 484 and 485 occurs. Restore the 201–133 arm by replacing 132 with 228 in the reflected set and reading the new order from 133. This produces 185 edges ending at 269. In both orders one can also replace 299 by 314 between 298 and 315. The [verifier](construct.py) checks the four orders separately, including all 17,205 pairs per order.

## Rebuilding without 193

The [180-edge path at placement 212](../339-rebuilding-at-1-and-97/joined-212.json) can be changed into **four 184-edge paths**. The longer native return has tips 1 and 97. At each of placements 207 and 216 one order uses native vertex 42 and one omits it. Both designated returns cross at both tips. These four orders run from 465 to 468 and omit 193. The [order at 216 with 42](record-184.json) keeps exactly the four native runs of the marked route.


Start with the 180-edge order and use the following changes to its vertex set. The order of a connected induced path is determined by one endpoint.

1. Remove 42, 298, 322, 361 and 365. Add 258, 266, 290, 339, 363, 369 and 371. Starting at 395 gives 182 edges at placement 212.
2. Replace the 34-edge native return by [placement 216](../336-removing-the-native-extension/next/paths-34.json.gz). In the opposite facet remove 258, 263, 266, 299, 323, 339 and 363. Add 267, 298, 314, 322, 338, 359, 370, 465 and 467. Starting at 465 gives 184 edges.
3. Independently replace the middle of the segment $(298,290,34)$ by 42 and the middle of $(6,22,23)$ by 7. The latter choice changes the placement to 207. Each new middle vertex meets exactly the same two neighbours as the old one and the two new vertices are nonadjacent.

[Reconstruction](construct.py) checks range, distinctness, native supports, four crossings and all 17,020 unordered vertex pairs in each final order. Run `python -B milestones/dec12-returns/construct.py` from the repository root.
