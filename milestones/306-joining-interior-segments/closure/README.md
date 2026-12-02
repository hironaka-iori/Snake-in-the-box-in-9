# Iterated redrawing of three coordinates on 168 edges

**Exactly 4,925 snake shapes of length at least 189 are reachable from the specified 3,422 starting shapes by any number of these moves.** They comprise 3,752 shapes of length 189, all 1,042 archived shapes of length 190 and all 131 archived shapes of length 191. Their maximum is 191. Shapes are identified under translation, coordinate permutation and reversal. The starting collection is the union of the 2,616 Round 299 shapes and the 806 complementary Round 300 shapes of length 189. It contains all 1,794 distinct 189-edge subpaths of the archived 190- and 191-edge snakes. [Starting sources](seeds.json.gz) · [Complete closure](closure.json) · [Coordinate verification and predecessor chains](verification.json)

## The move

Choose a consecutive 168-edge interval and three coordinate directions. Project the interval onto the remaining six coordinates, retaining the entire ordered sequence, including consecutive repetitions. Redraw the three omitted coordinates so that their combination with this projected sequence gives an induced snake. From both tips of the new interval, grow arbitrary tails. Keep every result of length at least 189 for the next move. Any 168-edge interval of a longer source can be included within a 189-edge window of that source, so these windows suffice for subsequent searches. A putative result longer than 192 could be shortened to 192 without losing its chosen 168-edge interval. [Four-colour characterisation](../colour/README.md) · [Enumeration](closure.py)

For two 189-edge shapes this move is reversible. If one contains a redrawing of an interval of the other, both contain the same six-coordinate trace after their coordinates have been aligned. The original three coordinates and its two tails can be reconstructed in reverse. Thus the 3,752 shapes are exactly the union of the connected components meeting the starting collection in the graph of 189-edge shapes sharing such a trace.

## Generation counts and completeness

| Distance from the starting collection | 189-edge sources searched | New 189-edge shapes | Newly reached 190- and 191-edge shapes |
|---:|---:|---:|---:|
| 0 | 3,422 | 278 | 1,173 |
| 1 | 278 | 52 | 0 |
| 2 | 52 | 0 | 0 |

Each of the 3,752 sources has 22 interval starts and 84 triples of omitted axes. All 6,933,696 choices were covered. Equivalent projected traces and isometric redrawn intervals share an exhaustive calculation. Each cache can forget an old entry and recalculate it. The search considered 7,246,603 colourings and visited 83,982,875 free-tail states. No chart was left unfinished. The 18 batch records include all newly reached paths in literal vertex order, the source index, the three axes, the starting offset and both tail lengths. The independent reader reconstructs the source list, verifies adjacency, checks for repeated vertices and chords, compares the retained six coordinates vertex by vertex, checks donor coverage and reconciles every high path with the archive. [Batch records](blocks/) · [Independent reader](verify.py) · [Guarded runs](runs/)

The greatest distance from the original 3,422 shapes is exactly two. For example, seed 90 produces shape 3498, which produces shape 3700. The complete first generation excludes a one-move construction of shape 3700 from any seed. The verification ledger records both moves for each of the 52 shapes at distance two. [All 52 shortest predecessor chains](verification.json)

## Recognising an archived path from one projected interval

A 190- or 191-edge snake belongs to the archive exactly when one of its 168-edge intervals, projected onto some six coordinates, gives a trace occurring in the final 3,752-shape collection up to cube symmetry and reversal. In the forward direction, each archived snake has 189-edge windows in the initial collection. Conversely, if a projected trace agrees, the four-colour enumeration includes the original three coordinates and the two-sided extension includes the original tails. A 192-edge snake must therefore avoid every such trace at all 25 possible offsets and all 84 choices of the omitted axes. This criterion concerns all 2,100 choices in a candidate, even when its unprojected interval is absent from the archive. [Enumerated attainments](closure.json)

## Leaving the collection by retaining a shorter interval

Among 108 earlier 189-edge constructions outside the 3,422 seeds, 101 were recovered independently by the 168-edge closure. The other seven are reached from original seeds 1477, 1745 or 1746 by retaining 152 projected edges. For these seven, the saved literal alignments extend to 155 or 156 edges. This supplies explicit escapes when fewer edges are retained. The 108 pilot constructions did not enter the initial collection. [Seven paths, sources and alignments](escapes.json) · [Earlier 108 constructions](../colour/first-189.json)

## Comparing two projected traces without enumerating coordinate triples

Let the two aligned transition sequences be $u_1,\ldots,u_L$ and $v_1,\ldots,v_L$ in an $n$-cube. Form a bipartite graph with one vertex for each coordinate on each side. Join labels $u_i$ and $v_i$ for every position $i$, ignoring repeated edges. Write $m$ for the number of connected components consisting of a single left label joined to a single right label. Let $z_1$ and $z_2$ count unused labels on the respective sides. The maximum number of coordinate axes on which the two projected traces can agree, after a permutation and translation, is
$$
m+\min(z_1,z_2).
$$

For a used visible label on the first side, the corresponding visible label on the second must occur at exactly the same positions. Their two vertices therefore form one of the single-edge components. Each unused visible label must be paired with an unused label on the other side. Conversely, keep all single-edge components and pair as many unused labels as possible. Each aligned transition is either visible on both sides with matched labels, or omitted on both. Translating the initial projected vertices to coincide gives identical projected walks. Any smaller requested number of visible axes is obtained by discarding matched pairs.

For $n=9$ a six-coordinate match exists exactly when this count is at least six. The independent search fixes an orientation and relative starting position of the two complete words. For a proposed minimum length, every sufficiently long interval in this alignment contains the intersection of its candidate windows. If that intersection already fails the criterion, every such interval fails. For surviving alignments the implementation enumerates the starts and extends every matching interval until extension fails. It checks both directions of every source and records an explicit coordinate map for each maximum. [Independent comparison](Visible.cs)

## How long a projected interval permits an exit?

For the seven explicit outside paths, in the order of the saved probe list, the exact longest projected matches to **any** of the 3,752 members are **161, 162, 162, 161, 164, 160 and 157 edges**. The matching intervals may start anywhere, and each path may use its own triple of omitted coordinates and its own cube isometry. For each path, a longest match is a construction with that retained length. Any one-step construction with a longer retained interval would give a longer match.

Two calculations give the same seven maxima. The first indexes masked transition words using distances to the previous occurrence of each retained coordinate. It compares prospective matches literally with a bijection of retained axes, including after a hash collision. Every optimum has a 155-edge prefix by the known alignments. Both directions and all possible offsets of each source are covered. The second calculation compares unmasked label pairs and counts axis labels that can be simultaneously retained. The placements were independently read back and checked against both full vertex sequences. [Maxima and seven attaining alignments](escape-thresholds.json) · [Independent maxima and placements](independent-thresholds.json) · [The seven paths](../colour/outside-closure.json)

Consequently the greatest one-step retained length that reaches **some** 189-edge shape outside this family lies between 164 and 167. The construction attaining 164 proves the lower bound. Any shared interval of at least 168 would contain a shared 168-edge subinterval and would place the path in the closed family. Whether a different outside path attains 165, 166 or 167 remains open.
