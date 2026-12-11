# Round 326. Rebuilding both opposite-facet connectors

**Theorem.** Fix any isometric copy of the first 89 edges of eight-dimensional donor 59 in a coordinate facet of the nine-cube. Require at least two other runs in that facet to be entered and left by crossings. Every such snake has at most 190 edges. With both returns of exactly two edges, an explicit snake has 177 edges. Allowing a three-edge return gives 180. The maximum within the wider family therefore lies between 180 and 190 inclusive.

The 172-edge starting example has six crossings. Its horizontal run lengths sum to 166. Both outer ends lie in the opposite facet. It is one of the six-crossing choices among the five-, six- and seven-crossing arrangements considered here.

## Constructions

Both internal opposite-facet connectors were discarded and rebuilt in different orders, with randomly removed available sites to vary the possible shortest connections. A beam search regrew both ends. The resulting 174- and 175-edge paths supplied opposite-facet sites for a second search. Fixing some of those sites and choosing all remaining sites jointly gave a 177-edge path with horizontal runs of lengths 6, 89, 10, 2, 6, 2 and 56. No donor restriction was imposed on either connector. [Beam reconstruction](grow.py) · [177-edge sequence](witness-177-0-0.json)

Retaining the same main arm, one two-edge return and one three-edge return gives a 179-edge path. Adding isolated native site 42 as an endpoint gives 180. Its horizontal run lengths are 0, 9, 89, 61, 2, 6, 3 and 3, with seven crossings. All 181 vertices are distinct. Of their 16,290 unordered pairs, precisely the 180 consecutive pairs have Hamming distance one. [179 edges](witness-179-2-0.json) · [180 edges](witness-180-2-1.json) · [Independent verification of all saved sequences](audit/witness-checks.json)

## All lengths from 191 upwards

Exactly ten native sites outside the arm avoid all its internal vertices. Among their 1,024 subsets, six can contain two nonterminal returns. The common return is the path 45, 47, 63. The other is 36, 52, 60 or 52, 60, 56, or the four-vertex path 36, 52, 60, 56. Vertex 42 is the only optional addition. It must be a global endpoint when selected. The main arm cannot extend in its own facet. Every one of the 312 possible orders, orientations and crossing choices up to whole-path reversal has an explicit realisation. [Classification and proof](audit/README.md) · [Connecting sequences](audit/orders.json.gz)

For each of the six sets, choose all eligible opposite-facet vertices. Impose the crossing and local degree conditions, exactly two global endpoints, and at least 96 vertices of each parity. These counts are necessary for every path of at least 191 edges. The square, three-face and four-face occupancies bound every induced linear forest. A clause forbidding an induced cycle is also necessary. All six formulas have checked LRAT refutations. An independently written encoder regenerated every formula hash and checked all cycle clauses and face capacities. The six negative decisions at 191 have no fixed opposite sites beyond those forced by the native runs. Pinned searches at lower lengths served to construct paths. [Decision procedure](decisions.py) · [Decisions and proof checker receipts](decisions.json) · [Compressed certificates](proofs/) · [Independent formula audit](audit/formula-replay.json)

## Comparison and next construction

In the six-cube the longest main run permitting two nonterminal returns has six edges. With a six-edge main run, two returns of two edges each give at most 25 edges. To reach 25 both connectors must be geodesics and the main run must be outermost among the three marked runs. A three-edge return permits 26. Two independent enumerations agree on each length with the shorter returns. [Six-dimensional proof, sequences and counts](geometry/README.md)

Release tip 11 of donor 59 while keeping its initial 88 edges. Of the 33 native occupations that genuinely shorten the arm, 27 include site 43, which obstructs restoration of tip 11. Three allow both returns to have three edges. Releasing the other tip instead leaves only six genuinely shorter occupations. [All shortened configurations and constructions](geometry/shortened.json) · [Marked route](../../further-research/routes/ACTIVE.md)

The unrestricted bounds remain \(191\leq a(9)\leq230\). The contributor's unconditional theorem and its saved passing audit were inspected. The whole dependency chain has yet to be independently rebuilt. [Contributor results with hypotheses and revisions](collaborators.md) · [Both compiled papers](manuscripts.json)
