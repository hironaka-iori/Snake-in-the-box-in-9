# Mandatory runs and cut vertices

Fix the occupied and unoccupied vertices of one facet of a nine-dimensional cube. A completion is an induced path with precisely this occupancy in the fixed facet. The vertices on the other facet may change freely.

## Crossing choices

Write $t$ for the bit separating the facets. An isolated occupied vertex of the fixed facet must be a global endpoint. Its sole possible neighbour is its copy across $t$. An occupied vertex of degree two in the fixed facet cannot cross. An occupied vertex of degree one either uses its crossing edge or is a global endpoint. Thus, if there are $e$ degree-one vertices and $s$ isolated vertices, all possible crossing patterns are covered by at most

\[
\sum_{i=0}^{2-s}\binom ei
\]

choices of which degree-one vertices stop. An unavailable opposite copy forces a stop. A compulsory opposite copy forces a crossing. These two rules reduce the count before enumeration.

## A bound from cut vertices

For each crossing pattern, let $F$ be the compulsory vertices and $D$ the available vertices after enforcing the degree and endpoint conditions. Every feasible path contains $F$ and lies in $D$. In the graph induced by $F$, a cycle or degree greater than two makes the case impossible. Otherwise every component of $F$ is a path or a singleton. Contract each such component to one vertex in the graph induced by $D$, obtaining $H$. Keep a list of the original cube vertices represented by each vertex of $H$.

**Proposition.** Every completion is contained in the union of the original cube vertices represented by a sequence of blocks along one path of the block-cut tree of $H$. The union contains every member of $F$. If a particular global endpoint is compulsory, the block at its end of the sequence contains the vertex representing that endpoint.

**Proof.** A completion traverses each compulsory nonsingleton component consecutively. Its internal vertices already have their two path neighbours, so it can enter or leave only at an end. Contracting these intervals maps the completion to a simple path in $H$. The blocks containing the edges of a simple path occur in order along a single path of the block-cut tree. Leaving a block and returning to it would revisit a cut vertex. An endpoint lies in the first or last block, as appropriate. The case of a completion contained in a single contracted vertex is included in any incident block. If both global endpoints lie in one compulsory component, that component is the entire completion.

Whenever an endpoint is free, the corresponding end of the tree path may be extended to a leaf block to obtain an upper bound. For each permitted tree path let $U$ be its union of original cube vertices. Reject it if any compulsory vertex lies outside $U$. A retained tree path admits at most

\[
\min\bigl\{|U|,\,2\min(|U_{\mathrm{even}}|,|U_{\mathrm{odd}}|)+1\bigr\}-1
\]

edges, since cube parity alternates along a path. If an archived donor image $A$ has a published overlap ceiling $h$ at lengths of at least 192, a completion in this length range also has at most $h+|U\setminus A|-1$ edges. A ceiling below 192 excludes this branch at the target. A stored source from R291 or R292 contained entirely in $F$ gives an immediate exclusion.

The numerical bounds involving an overlap premise apply to a hypothetical path of at least 192 edges. A computed ceiling below 191 in an individual branch establishes exclusion at 192 only. Each whole fixed-facet problem has its archived 191-edge donor as a construction.

## Pilot results

For the first forty representatives in the Round 297 face catalogue, the endpoint count gave 15,053 possible crossing choices. The compulsory degrees and connectivity excluded 6,704 choices. The size and overlap bounds excluded twelve more, and the block-cut bound excluded a further twelve. Each of the forty representatives retained at least one open choice. The smallest whole-case ceilings were 196 edges for class 18 and 197 for class 0. [All crossing choices and bounds](corridors.jsonl)
