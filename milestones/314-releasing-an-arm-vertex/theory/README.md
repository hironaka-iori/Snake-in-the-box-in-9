# Which donor sites must be released?

Let the donor be an induced path with successive vertices $q_0,\ldots,q_m$. Choose $l<r$ with $r-l\ge2$, and a translation $t$ of weight at least two. Retain the translated interval $I=[l,r]$ and the untranslated exterior $E=[0,l]\cup[r,m]$. Each port index belongs to both index sets. Its two copies are distinct cube vertices. Write $D=\{q_i:0\le i\le m\}$ and $B(x)=\{v:\mathrm d(v,x)\le1\}$.

## The minimum number of exterior deletions

Define the set of exterior indices

\[
 X=\{j\in E:\ \text{some }i\in I\text{ has }q_j\in B(q_i\oplus t)\}.
\]

Suppose the two ports and original endpoints must survive. A set of deleted internal exterior indices $S$ leaves exactly the intended retained path pieces if and only if $X\subseteq S$. Indeed, a conflicting pair between different pieces is a repeat or an edge between one translated and one exterior site: in any reconstruction these two positions are separated by at least two steps. Other pairs inherit their donor distances, and deletion only splits retained arms into shorter intervals. The two old ports are nonadjacent since $r-l\ge2$. Thus every index of $X$ is compulsory, and removing precisely $X$ suffices for this stage whenever it misses the protected indices. Whether the resulting gaps can be joined is a separate geometric condition. In particular, an unrestricted number of consecutive compulsory deletions still creates just one additional gap. With optional enlargement, the fewest gaps needed to contain them is the number of exterior arms on which they occur, provided that no protected interior site separates them on that arm.

There is a corresponding exact criterion when sites may be released on either side. Form the bipartite graph of conflict pairs on the disjoint *copies* of $I,E$. The set of positions to release must be a vertex cover. If a conflicting pair has two protected ends no such repair exists. Otherwise all neighbours of protected positions are compulsory. Remove the compulsory vertices and their incident edges. The minimum further number of releases is the maximum size of a matching in the remaining bipartite graph, by Kﾃｶnig's theorem. Internal donor sites may be deleted consecutively. In this criterion neighbouring surviving intervals retain their chronological order, and all new connections still have to be found.

## Two translated endpoints after deletion

Write $h_l=q_l\oplus t$, $h_r=q_r\oplus t$. If only exterior sites in $S$ are erased, then

\[
 D\cap\bigl(B(h_l)\cup B(h_r)\bigr)\ \subseteq\ \{q_s:s\in S\}.
\]

For an old exterior index this follows directly from the conflict criterion. For an old interior index $j$, the condition $q_j\in B(h_l)$ would give $q_j\oplus t\in B(q_l)$. The translated copy of $j$ and the untranslated copy of $l$ both survive, so this is impossible. The argument at the right port is identical. The same inclusion holds if releases are permitted on either side and the right-hand side uses their original indices together.

Consequently the cardinality of the union of the two closed donor neighbourhoods is a lower bound on the required releases, computable before selecting a connection. Their overlap is empty when the two port sites are at Hamming distance at least three. At distance two it is contained in the two common neighbours. In particular, if each translated port has at least $d$ donor contacts, at least $2d$ sites must be released for port distance at least three and at least $2d-2$ for distance two. These lower bounds concern the distance **between** the two translated ports, independently of the translation weight.

**For a dominating donor with one internal exterior deletion, the translated ports must be two distinct private neighbours of the erased site.** A private neighbour here is a cube vertex whose closed neighbourhood meets the donor only at that site. To see this, domination supplies at least one donor contact per port, and the only contact each can have is the erased site $q_s$. Neither port can equal $q_s$, since the donor neighbours of $q_s$ would then be further contacts. Both ports therefore differ from $q_s$ in exactly one bit, and these bits are distinct. The distance between them, and between the original ports, must be exactly two. In particular $r-l$ is even.

Moreover, $q_s$ itself **cannot reappear anywhere** in a completed induced path. Its two original donor neighbours survive and are distinct from the two translated ports, which have no donor neighbour other than $q_s$. If $q_s$ were used, these four distinct neighbours would all be present, violating the degree bound of two. The gap at $s$ has endpoints at distance two. Its only possible two-edge repair therefore uses the other common neighbour, $q_{s-1}\oplus q_s\oplus q_{s+1}$. A longer repair must contain at least four edges. The arguments apply in every dimension, in particular to all 127 dominating members of the archived 191-edge bank. [Donor classification](../../313-three-coordinate-intervals/ports/README.md)

For an arbitrary donor and one released site $q_s$, every possible translated port is either a pre-existing hole of the donor or a private neighbour of $q_s$. Enumerating distinct pairs $x,y$ from this combined set determines $q_r=q_l\oplus x\oplus y$ for each possible $l$, with at most two translations. The exterior-contact criterion then decides cleanliness exactly. This also covers intervals that were already clean before deletion. [Direct enumeration](contacts.py)

## Exhaustion on the archived 190- and 191-edge donors

For all 131 archived 191-edge donors, 107,968 choices of erased exterior site, ports and translation passed the endpoint condition. None left mutually compatible retained pieces. For all 1,042 archived 190-edge donors, 3,250,880 endpoint choices gave only two compatible arrangements. Both have interval $[3,187]$, mask 192 and released index 2, on donors 434 and 435. For each gap with endpoints $a,b$, allow its endpoints and all unoccupied sites whose only possible contacts with the fixed pieces are at $a,b$. In both arrangements all three pairs are disconnected even individually. Thus the one-release operation has no completion from any archived donor of either length. All translation weights from two through nine are included. [All 131 record donors](records.json) · [All 1,042 shorter donors](near190.json) · [Residual connectivity decisions](near190-remaining.json)
