# All native occupations containing the four marked arms

Keep the initial 12-edge arm from 34 to 36 and the marked 35-edge arm from 201 to 133 as native subpaths. Keep the unique 13-edge return and a 35-edge return in the two native compartments. Both of these designated returns cross at both tips. The two other arms need only be contained. Additional native components and both global ends are allowed in the following classification.

**There are 1,936 candidate native occupations. Exactly 968 contain vertex 42 and exactly 968 omit it.** The count screens the native geometry; it does not claim every occupation has an opposite-facet completion.

| Vertex 42 | Vertex 193 | No detached site | One detached site | Two detached sites | Total |
| --- | --- | ---: | ---: | ---: | ---: |
| Absent | Absent | 858 | 34 | 10 | 902 |
| Present | Absent | 858 | 34 | 10 | 902 |
| Absent | Present | 24 | 32 | 10 | 66 |
| Present | Present | 24 | 32 | 10 | 66 |

The only sites that can extend an arm are 42 at tip 34 and 193 at tip 201. The latter extension is compatible with 24 of the 858 longer returns. Every other additional site is isolated within the native facet. If it occurs, it is a global endpoint and its opposite mirror must be occupied. A possible pair of detached sites is always nonadjacent; the two possibilities are $\{1,69\}$ and $\{69,97\}$. With 193 absent, exactly 834 of the 858 cores admit no detached site. With 193 present, two of the 24 compatible cores admit none. The availability of detached sites is the same for the two choices of vertex 42.

**For all 968 occupations containing 42, the exact family maximum is 191.** The main audit covers the 858 cores without 193 or detached sites. Seven earlier refutations cover all 24 bare cores containing 193. For each of the remaining 86 occupations, the endpoint reduction below and 15 checked group decisions exclude 192 and all longer lengths. The separate endpoint audit reproduces the native groups and opposite domains, counts the pinning clauses and other formula dimensions, and checks the proof-replay receipts against the saved proof sizes. The 191-edge construction for the 858-core family supplies attainment. [Four-component audit and witness](coverage.md) · [Additional decision coverage](end-audit.json) · [Endpoint audit program](end-audit.py)

For each longer-return placement, begin with the four unextended ordered paths. An additional native site cannot be adjacent to a native interior, whose two path neighbours are already present. Each designated tip already has a required crossing and one native neighbour. Hence any new native site touches none of these saturated sites. Enumerate every subset of the remaining candidates, retaining only native linear forests with at most two singleton components. For every retained subset, the two designated runs remain unmodified, the two other arms have only the extensions above, and the other native sites are singletons. Independently, extend each optional arm where possible, remove the four runs and all their native neighbours from the eight-cube, and take every subset of the residue. This second calculation gives the same occupation lists. [Complete classification and endpoint groups](extra.json) · [Both calculations](coverage_extra.py)

## Exact endpoint reductions

Fix the optional arm extensions and one nonempty set $S$ of available detached sites. A snake of length at least $L$ with exactly these native extras exists **if and only if** the four-component core has a snake of length at least $L-|S|$ with every $256+e$, $e\in S$, as a global endpoint. Delete the native endpoint or endpoints in one direction. In the other, append each native $e$ to its far mirror. Its only neighbour on the enlarged path is that mirror. When two sites are appended, they are distinct and nonadjacent. This preserves both required returns.

For target 192 with 193 absent, there are five one-end cases at threshold 191, for $e=1,69,77,95,97$, and two both-end cases at threshold 190. With 193 present, the one-end case for 77 disappears. In the far-facet formula for a core, require the opposite site $e$ to be selected and to have exactly one selected horizontal neighbour. There is no selected core native vertex opposite it. The JSON gives the eligible longer-return indices for every case, both projected and nine-cube endpoint labels, and the reduced edge threshold.

| Detached native site(s) | Eligible longer returns without 193 | Eligible longer returns with 193 |
| --- | ---: | ---: |
| 1 | 5 | 5 |
| 69 | 20 | 20 |
| 77 | 2 | 0 |
| 95 | 2 | 2 |
| 97 | 5 | 5 |
| 1 and 69 | 5 | 5 |
| 69 and 97 | 5 | 5 |

If the corresponding four-component core is already bounded by 191, a trimmed one-end case must have exactly 191 edges. A trimmed two-end case has even length, since both specified opposite endpoints have even nine-cube parity. Hence its only possible length is 190, with 96 even and 95 odd vertices. These statements concern completion to at least 192 with the indicated detached sites.

An extra endpoint can sometimes be moved into the opposite facet without losing an edge. Write $x_v$ for occupation of the opposite vertex projected to $v$. After deleting native $e$, suppose its far endpoint can be extended by a new opposite vertex whose projection is $u=e\mathbin{\mathrm{xor}}2^j$. The native site $u$ is vacant because $e$ was detached. Thus the extension is legal exactly when $x_u=0$ and no opposite neighbour of $u$ besides $e$ is occupied. If the four-component family is already excluded at the full target, each surviving one-end case satisfies, for every $j$,

$$
x_{e\mathbin{\mathrm{xor}}2^j}
\ \lor\!
\bigvee_{k\ne j}x_{e\mathbin{\mathrm{xor}}2^j\mathbin{\mathrm{xor}}2^k}.
$$

Only one of the eight first neighbours is occupied in the trimmed core path, so at least four occupied distance-two sites are needed to cover the other seven directions. For two detached endpoints, an extension available at each end would give a core snake of the original length. The two proposed opposite extensions must be distinct since a common vertex would already touch both endpoints, and they cannot be adjacent because the two detached projections have equal parity. Thus at least one end satisfies all eight clauses if the bare core is excluded at the full target. If both one-detached-site families are also excluded there, the clauses hold at both ends.

## The square transfer when vertex 42 is absent

The only occupied native neighbour of 42 is 34 in every configuration above. None of the four designated crossing projections or of the detached endpoint projections belongs to
$$
N(42)=\{10,34,40,43,46,58,106,170\}.
$$
Consequently the earlier square exchange applies without losing a mandatory crossing. If the two opposite vertices 290 and 298 are absent, extend the native endpoint 34 by 42. If both are present, replace the consecutive segment $34,290,298$ by $34,42,298$. If only 298 is present, orient the path from 34 towards 298, reverse the prefix ending immediately before the predecessor of 298, omit that predecessor, and join 34 to 298 through 42. The omitted vertex is an opposite neighbour of 298 and hence cannot be the mirror of a required return tip or a detached endpoint. If only 290 is present and terminal, replace it by 42.

After the corresponding 42-present class has been excluded at the target, the only possible 42-absent case therefore has **290 present and nonterminal and 298 absent**. Removing one or two detached native endpoints preserves these opposite occupancies and the degree of 290. For the residual four-core decisions, impose selection of projection 34 and at least one of its horizontal opposite neighbours, prohibit projection 42, and pin the required far endpoints. The thresholds remain 192, 191 and 190 for zero, one and two detached sites respectively. Each use of the square reduction requires the 42-present exclusion for the same longer-return placement, the same 193 choice and the same detached set. [Ordered square exchange](../../332-escaping-the-native-exchange-component/target/square.md)

The same argument applies to the second optional extension in the 24 placements admitting 193. The only occupied native neighbour of 193 is 201. Its native neighbours are
$$
N(193)=\{65,129,192,195,197,201,209,225\},
$$
which excludes all four designated tips and all eligible detached sites in these placements. The four-site square now consists of native 201 and 193 and their opposite mirrors 457 and 449. Once the corresponding 193-present occupation is excluded, the 193-absent case can survive only with **457 present and nonterminal and 449 absent**. The two square reductions may be applied in succession. Any projection in $\{34,42\}$ is at Hamming distance at least five from either 201 or 193. Occupation and degree at the first square's opposite vertices consequently survive every local insertion, deletion or edge change in the second square. Reversing a surviving subpath leaves its edges unchanged. With both extensions absent and the corresponding extended cases excluded, both residual conditions hold simultaneously. This second reduction gives no implication for the other 834 placements, where adding 193 would touch another native site.
