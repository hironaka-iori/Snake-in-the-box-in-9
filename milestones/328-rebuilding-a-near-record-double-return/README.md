# Round 328. A one-edge gain by changing the roles of two returns

Use the labelled 190-edge snake at index 883 of the 190-edge archive. Its native components have 34, 47 and 13 edges in path order. The middle component is donor 59 at positions 23 through 70. Both other components are nonterminal. The opposite-facet connectors and both ends are free in the following results.

**With both returns nonterminal, the exact maximum is 190, even after releasing any one of their four tips. Release vertex 36 from the shorter return and allow the two components to become terminal. The exact maximum through the three placed intervals of 47, 34 and 12 edges is then 191.** The latter upper bound permits every other vertex in both facets, all crossing choices and every placement of the endpoints. Both results transfer under all cube isometries of the specified configuration.

## The 190-to-191 construction

From the 190-edge parent remove native site 36 and opposite site 436. Add opposite sites 420, 432 and 440. The resulting path has horizontal runs of lengths 12, 47, 47, 47 and 34, separated by four crossings. The original 47-edge main run stays internal. The two former returns now form the terminal runs. Among the 192 distinct vertices, exactly 191 of the 18,336 unordered pairs have Hamming distance one, all consecutive. The canonical transition word agrees with archived class 37. [190-edge parent in donor coordinates](../327-releasing-a-tip-for-two-returns/nearby/matches.json) · [Ordered 191-edge construction](witness-191-cb120203bd1f.json) · [Independent verification](audit/witness-checks.json)

The search that found this path retained the 47-edge arm, shorter sections of the other two runs and twelve further sites. Inspection of the resulting sequence showed that the whole 34-edge run and all but vertex 36 of the 13-edge run survive. This observation gave the stronger containment question.

## Two exact maxima

With both long returns intact, site 133 is the only possible additional native site. It lengthens the 34-edge return. If one native return tip is released, the additional sites are drawn from that tip and 133. The five containment questions have ten distinct native occupations in total. For each, force both tips of each nonterminal return to cross. Allow all opposite sites and enforce the degree and parity conditions of an induced path of at least 191 edges. Ten checked LRAT refutations exclude this threshold. The original 190-edge snake contains every one of the trimmed intervals and attains each of the five maxima. An individual occupation in which a released tip is required absent need not attain 190. [All native occupations and proof](audit/README.md) · [Ten decisions](decisions-32810.json)

For the second maximum, require only the 47-edge run, the 34-edge run and the shorter run with vertex 36 removed. The two parity formulas at threshold 192 allow arbitrary additional sites in both facets. Neither formula fixes a crossing, endpoint, occupation of the original facet or further site. A candidate touching a saturated compulsory vertex or joining two vertices of one compulsory component would give a forbidden degree or cycle. All remaining sites can be selected. Both refutations were replayed, and independently reconstructed formulas and raw proof files match their recorded hashes. [Two decisions at 192](decisions-32816.json) · [Independent containment checks](audit/containment.json) · [Certificates](proofs/)

Across all ten ways of clipping two tip vertices there are 38 possible native occupations, of which 28 are new. Realisations of all 1,896 allowed order and port arrangements are recorded. These constructive checks do not give an upper bound for all two-cut cases. [Two-cut comparison](audit/two_cuts.md)

## Moving a return port

In eight dimensions, replacing native vertex 121 by 253 in 96-edge donor 17 moves one crossing from 245 to 113. The 14-edge main arm and the six-edge return survive and a section of the other return reverses. Removing eight opposite vertices and adding ten gives Carlson's 98-edge snake. Three analogous native replacements on the 34-edge return of the nine-dimensional parent move its crossing at 129 while preserving the 47- and 13-edge runs. They give the next starting configurations. [Checked 96-to-98 example and three nine-dimensional candidates](comparison/README.md) · [Marked route](../../further-research/routes/ACTIVE.md) · [Compiled papers](manuscripts.json)
