# Using both new crossings

Choose a 34-edge native return with tips 1 and 97, retaining the fixed short return with tips 161 and 178. Use the two marked arms with 42 present. Allow either choice at 193. Both designated returns cross at both tips. The [catalogue](../336-removing-the-native-extension/next/paths-34.json.gz) contains twenty placements for these tips. Site 193 touches just 201 in the native occupation before the extension, in all twenty cases.

## Two-edge connectors

Three compulsory opposite sites are 257, 353 and 417. They mirror the tips 1, 97 and 161. Each pair has Hamming distance two, so its common neighbours are obtained by changing either of the two differing bits.

| Opposite pair | Common neighbours | Consequence |
|---|---|---|
| 257 and 353 | 289, 321 | Either closes a cycle through the longer return. |
| 257 and 417 | 289, 385 | Site 385 touches 389 and 449. |
| 353 and 417 | 289, 481 | Site 481 touches 449. |

The first line rules out 289 and 321 at every length. In fact 289 touches all three compulsory sites. If 385 occurs then neither 389 nor 449 can occur, since 385 already has two neighbours. With 193 present, one of its arm's tips 133 and 193 must cross to connect that arm to the rest of the path. This requires 389 or 449, so 385 is impossible. Without 193, using 385 forces 133 to be a global endpoint and the arm to cross at 201.

With 193 present, using 481 forces 449 absent, 193 a global endpoint and 389 present. At an even edge length the second endpoint must then also have odd Hamming weight. In particular, **if 193 is present and crosses, any opposite run directly connecting 417 to either 257 or 353 has at least four edges**. The endpoints of such a run have the same parity and neither common neighbour is available. These restrictions do not presume that a direct connection occurs.

## Transferring exclusions to adjacent native choices

Return to the two groups with tips 1 and 122 or 26 and 97 and keep 193 absent. In the second group, replacing placement 1603 by 1687 exchanges native 7 for 22, preserving the tips. If 278 is absent then no opposite vertex touches the added native site. The order of the new interior is the catalogue order in the required direction. All other contacts are unchanged. Thus at 1603 every path with 184 or more edges requires 278 by the sharp result at 1687.

In the first group the corresponding labels are 253 and 254. At 253 an order of at least 184 edges must contain one of 374, 388 and 389. Otherwise replace the interior by that of 254 and apply the [conditional reflection](../336-removing-the-native-extension/next/README.md) to reach 1687. At 225 the same argument requires at least one of 267, 276, 337, 339, 388 and 389. These are necessary conditions only.
