# Rebuilding the middle between two inherited arms

**Any 192-edge snake in the nine-cube must leave at least five edges between its longest initial and final segments copied from the 131 archived 191-edge snakes.** The two segments may occur anywhere in their donors, in either direction. Each may be independently translated and have its coordinate axes permuted. If their lengths are $p$ and $s$, then $p+s\le187$.

For example, if the first 100 edges match a donor, at most 87 edges can match from the other end. The five intervening edges can each use familiar transitions. The restriction concerns how far the two consecutive matches extend.

## Proof and construction

Fix the two inherited lengths. Round 303 shows that neither can reach 150. For a free middle of three edges, this gives 55 splits after allowing reversal. For four free edges it gives 56. The search grew every possible middle from the first piece, then tried all relative placements of the second piece that could avoid a repeated vertex or a chord. There were 6,793,207,196 arm pairs for width three and 18,339,138,436 for width four, measured after extending the first piece and before eliminating impossible placements. Neither width attained 192. Rounds 301 and 304 already excluded a join with at most two middle edges and overlapping terminal segments. This proves the inequality for the stated donor archive. [Coverage, reductions and counts](bridges/README.md) · [Earlier widths](../304-missing-windows/README.md)

The corresponding construction does improve a shorter snake in eight dimensions. From the eight 96-edge donors outside the 96-edge windows of Carlson's optimum, one 79-edge terminal segment joins an 18-edge segment to give a 97-edge path. One more edge reaches Carlson's 98. The two segments can be taken from the same 96-edge donor. The coordinates of all 99 vertices and the placements are recorded. [Construction and vertex checks](construct/outside8-terminal-97.json)

## A restriction on every 182-edge segment

**Every one of the eleven 182-edge segments in a 192-edge snake must avoid the following construction.** Take a segment that includes an endpoint of any archived 190- or 191-edge donor. Join it at either end to an arbitrary segment from any donor in the same archive, using independent cube symmetries. Each segment must contribute at least one edge.

There are 181 ordered splits. Across 5,348,875,388 pairs of rooted segment shapes the search found 1,407,153 induced placements, and visited 15,923,150 states when growing both ends. At every split it reconstructed exactly the 1,042 archived 190-edge shapes and the 131 archived 191-edge shapes at those two lengths. None extended to 192. For a proposed 192-edge path, select any of its 182-edge segments; there are eleven choices for how its ten exterior edges are distributed. If the selected segment has this decomposition, the free extension search includes that distribution. This proves the assertion at all eleven positions. In fact, any interval assembled in this way has at most **181 edges** in a prospective 192-edge snake. To see this, the single inherited segment meeting a donor endpoint has at most 159 edges by Round 278. If the two pieces covered more than 182, shortening the other piece at its far end would leave precisely 182 with the same donor endpoint. Thus any such interval must leave at least eleven edges outside it. [Per-cut counts and direct verification](construct/conclusions.json) · [Construction proof](construct/README.md)

## Other placements of the two arms

- [Joining two donor segments and rebuilding both ends](construct/README.md) uses all 1,173 archived 190- and 191-edge donors. One segment contains a donor endpoint. The other may come from any position. Both outer ends of the resulting path are free.
- [Moving the terminal runs of a single donor](translated/README.md) keeps its actual prefix and suffix while allowing a translation or a coordinate swap and then a translation of the suffix.
- [Replacing an interval at its original tips](fixed/README.md) gives a closed formula for the number of induced paths exactly two edges longer than the Hamming distance between their endpoints.
- For fixed, disjoint arms with no edge between them, delete the non-tip arm vertices and their neighbours, keeping the two tips. Every feasible middle is an induced path between the tips in the remaining graph. It uses just the chain of biconnected blocks between them. Choices of induced subpaths through successive blocks can be concatenated independently, so their attainable lengths add. The proof in the [full paper](../../paper/snake9_research.tex) gives both a construction and an upper bound for the chosen arm placements.

## How much of a 190-edge donor must change?

A single replacement gaining exactly two edges from an archived 190-edge path, while preserving both original tips of the replaced interval and the entire exterior in place, must remove **at least 33 consecutive donor edges**. All 5,818,528 cuts removing between 1 and 32 edges were exhausted across the 1,042 donors. None admitted a replacement two edges longer. This also covers intervals touching an endpoint when the original endpoint is retained. A longer replacement with other endpoints, an additional change elsewhere, or a gain larger than two falls outside this census. [Lengths 1–16](fixed/q9-all-1-16-100000.json) · [Lengths 17–32](fixed/q9-all-17-32-100000.json)

In eight dimensions, no such fixed-tip replacement gained two edges in any of the 22,308 cuts of lengths 1–24 across the eleven 96-edge donors. Moving just the final edge of donor 15 gave a different outcome. Keeping its 95-edge prefix and joining the moved edge by two free edges reconstructed Carlson's 98. [Fixed-tip census](fixed/q8-all-1-24-100000.json) · [Explicit reconstruction](translated/q8-98-w2-12-arm1-swap1-0-11-cap100000-0-blocks.json)

## Literature and global bounds

The verified 191-edge witness and the contributor's audited upper bound give $191\le a(9)\le230$. The full independent rebuild of the upper-bound proof remains pending. This round concerns reconstructing a path from specified donors. The primary literature supplies record paths and computational comparisons. [Verified witness](../../outputs/snake9_witness.json) · [Contributor audit](https://github.com/hironaka-iori/Snake-in-the-box-in-9/blob/3f1316a16c2950387cfbe82376d0d29cfe14cafb/milestones/37-230-feasibility/audit230/final-audit.txt) · [Orland and collaborators](https://arxiv.org/abs/2607.15270) · [Kunt and collaborators](https://arxiv.org/abs/2611.25268)

## Resumption

Stay with arm reconstruction. Use 190-edge donors containing a transition pattern absent from all 191-edge donors, take both pieces from interior positions and freely grow both ends. The full 182-edge census has exhausted every join with at least one terminal donor piece. The next unrestricted case uses two pieces that occur only in donor interiors. A balanced join would take 96 edges from each. [Active route](../../further-research/routes/ACTIVE.md)
