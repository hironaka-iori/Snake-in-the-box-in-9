# Extending the 12-edge arm across a square

Let a snake have the unique 13-edge short return, one of the 24 longest returns compatible with the extension by 193, the 12-edge native arm with endpoint 34, and the marked arm extended at 201 by 193. Let its native occupation be exactly these four supports, with both designated returns nonterminal. Vertex 42 has 34 as its sole occupied native neighbour. The native labels of the four compulsory opposite crossings are disjoint from the neighbours of 42 for all 24 placements. These facts are checked from the ordered native paths. Write 290 and 298 for the opposite mirrors of 34 and 42.

**Any such snake can be transferred to the same placement with the additional native vertex 42, keeping or increasing its length, except possibly when 290 is present and nonterminal and 298 is absent.**

* If both opposite vertices are absent, 34 is an endpoint of the snake. Append 42 there, gaining one edge.
* If both are present, the snake contains the segment 34, 290, 298, up to reversal, because both cube edges touch 290. Replace 290 by 42. The replacement has exactly 34 and 298 as its neighbours, so the new path has the same length.
* If only 298 is present, orient the snake as $x_0,x_1,\ldots,x_n$ with $x_0=34$, and write $x_j=298$. The neighbour $x_{j-1}$ is in the opposite facet since native 42 was absent. Its projected label is a neighbour of 42, so it is not one of the four required crossing sites. Use the new order

  $$
  x_{j-2},x_{j-3},\ldots,x_0,\ 42,\ x_j,x_{j+1},\ldots,x_n.
  $$

  It omits $x_{j-1}$, reverses the remaining prefix and introduces 42 between 34 and 298. The two pieces from the old induced path have no mutual edge after the deletion. The only neighbours of the new vertex are 34 and 298. Every required native vertex and opposite crossing site remains present.
* If only 290 is present and is a global endpoint, replace it by 42 at its native neighbour 34. This also preserves the length.

Every case preserves the two nonterminal returns and places no condition on their order. Therefore, after checking the 24 occupations containing both 193 and 42 at length 192 and above, a decision for a 193-only occupation need consider just the possible exception. It must contain 290, omit 298 and contain a horizontal opposite neighbour of 290. The refutation for the last twelve 193-only placements imposes these three conditions and records the digest of the required full two-extension refutation for each placement. [Residual conditions](decision.py) · [Decisions and dependency digests](results.json)
