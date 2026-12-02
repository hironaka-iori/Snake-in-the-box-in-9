# Four substitutions are necessary after any insertion

Delete one transition from any 192-edge snake in $Q_9$. For each of the 131 archived 191-edge snakes, in either orientation and under any global relabelling of its axes, **at least four remaining positions differ**. Round 307 had shown that the differing positions use at least five distinct axes and therefore number at least three. Here the axes of each substitution are unrestricted. [Earlier five-axis restriction](../../307-escaping-the-projection-family/insertions/README.md)

Enumerate the position and direction of the inserted edge. This divides the donor into two arms. If at most three of the original transitions change, one of the two arms has at most one changed transition. The two donor orientations allow this arm to be grown first in every case. Place it backwards from the insertion site, try every possible inserted edge, and then grow the other arm forwards using the remaining budget. The initial vertex of the construction fixes a translation. A simultaneous renaming of all axes leaves the enumeration invariant.

An extension by a unit step is legal precisely when the next vertex lies outside the closed neighbourhood of all vertices already present except the current tip. Enforcing this at each extension preserves distinctness and excludes all chords. The following shortcut decides the last part of the search.

## One remaining substitution

Let $p_0,\ldots,p_m$ be a donor arm already positioned at its start, and let $B$ be the closed neighbourhood of the old path except its current tip. The new vertices must avoid $B$. If all $p_1,\ldots,p_m$ avoid $B$, the literal arm works. Otherwise let $f$ be the first index with $p_f\in B$. Replacing the donor step on axis $a$ by one on axis $b$ translates its entire subsequent suffix by the fixed vector $e_a+e_b$.

For a fixed unordered pair $\{a,b\}$, list the cuts at which this substitution by itself gives an induced donor arm. A cut after $p_s$ can work only if $s<f$. Among the listed cuts with $s<f$, it is sufficient to try the **largest** $s$. Every such cut has an admissible unchanged prefix, and the translated suffix for the largest cut is contained in the translated suffix for each earlier one. Thus if any of them avoids $B$, the largest also avoids it. Internal induction was checked when listing the cuts. At most $\binom n2$ translated suffixes need to be compared with $B$, independently of the length of the remaining arm. This lemma decides existence and returns a construction. Distinct earlier successful cuts may yield additional solutions.

## Evidence

Across 131 donors, 192 cut positions and both orientations, all 50,304 oriented cuts were exhausted. The search admitted 1,182,485 first arms and 5,098,694 inserted edges. It visited 387,274,890 states on the second arms and made 198,180,306 final translated-suffix comparisons. Every donor completed without a 192-edge output. The two control reconstructions reached 98 and 191 edges and were checked directly for repeated vertices, consecutive adjacency and chords. [Donors 0–3](records-k3-0-4-cuts0-191.json) · [Donors 4–65](records-k3-4-66-cuts0-191.json) · [Donors 66–130](records-k3-66-131-cuts0-191.json) · [Eight-dimensional witness](control8-k1-0-1-cuts0-97.json) · [Nine-dimensional witness](control9-k1-0-1-cuts0-190.json)
