# Rebuilding arms around a saturated five-dimensional face

**An explicit 187-edge snake in the nine-cube contains a five-dimensional face whose occupied components have orders 7, 7, 1 and 1.** The previous construction with this property had 165 edges. In the new snake the four runs visit the face at vertex indices 127–133, 138, 160–166 and 171. The first 132 edges come from a known 191-edge snake. Checking all 17,578 unordered vertex pairs recovers exactly the 187 consecutive edges. None of the archived 3,754 snakes of length 189, 1,042 of length 190 or 131 of length 191 contains this face in any position. [Vertex sequence](transplant/snake-187.json) · [Archive comparison](transplant/archived-presence.json)

## How much of an existing snake can be kept?

With the four face components prescribed, at most 154 consecutive edges from any archived 191-edge donor can survive together in an induced linear forest. Once a connected snake with at least 179 edges is required, at most 142 consecutive donor edges can survive. The second bound follows from an exact maximum of 178 edges over all placements retaining a 143-edge donor interval. Both results cover every cube symmetry and reversal. [Proof, eight-dimensional comparison and finite certificates](transplant/README.md)

Keeping two separated pieces of a donor yielded fourteen distinct 187-edge snakes. In each case the two pieces contain 145 edges in total. Subsequent exchanges of vertices and entire eight-dimensional halves found further constructions at the same length. The facet calculation used 195 occupied marked halves and the complete 22,526-facet catalogue from Round 299, together with halves from the new paths. In this finite join family the maximum was 187, with 16 inequivalent shapes at that length. The maximum across all snakes containing the face is open. [Fourteen starting paths](transplant/high-seeds.json) · [Local reconstruction](grow/README.md) · [Facet joins](facets/README.md)

## Which dense forests resemble a saturated forest?

A saturated induced linear forest occupies half the vertices of a cube. In $Q_9$, every forest on at least 252 vertices is contained in exactly one saturated forest. At 251 vertices some forests admit no such completion. If one vertex of the forest may lie outside the saturated forest, the guarantee extends to 249 vertices. With two outside vertices it extends to 247. All three thresholds are sharp.

More generally, the greatest deficiency for which every forest lies within $s-1$ outside vertices of a saturated forest is

$$
R_s(n)=s(n-5)-\binom{s}{2}.
$$

This holds for $n\ge s+6$, and also for $(s,n)=(1,6),(2,7)$. The proof gives the unique saturated forest within this distance and constructs a counterexample at the next deficiency. For ordinary completions, the first time two completions are possible is deficiency $2^{n-4}$ in every dimension $n\ge5$. [Completion and minimum-distance proofs](theory/README.md) · [Full hierarchy and sharpness](theory/outliers.md)

The resulting census determines all induced linear forests on 247 to 256 vertices in the nine-cube by number of components. It gives exact edge maxima for 76 specified component counts. For a single prospective 192-edge snake, one consequence is that every eight-dimensional coordinate facet must contain between 71 and 122 vertices. [Counts and extremisers](dense/README.md) · [Research paper](../../paper/snake9_research.tex)

The verified single-snake lower bound is 191. The contributor's upper bound is 230. An independent rebuild of its full dependency chain remains pending. The next construction round starts from the newly verified 187-edge paths, changes the placement of the marked face or reconstructs larger regions around it, and seeks 192 edges. [Active construction route](../../further-research/routes/ACTIVE.md)
