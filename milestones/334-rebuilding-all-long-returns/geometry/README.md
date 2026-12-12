# Exact opposite-facet compatibility for 92 longer-return tip pairs

**For 72 of the 92 longer-return tip pairs, single-site exclusions and pairwise incompatibilities describe the choice of native support exactly.** They cover 310 of the 510 placements outside the original exchange component. In this calculation vertex 42 extends the 12-edge arm, vertex 193 is absent, the shorter designated return is the unique 13-edge path, and the longer designated return is a 35-edge maximiser. Both designated returns must cross at both tips. The formulas concern the compatibility of the opposite sites with some such native choice. To obtain a snake one must also enforce the opposite degrees, total size, two global endpoints and connectivity.

| Largest additional forbidden set | Tip pairs | Native placements |
| ---: | ---: | ---: |
| None | 2 | 2 |
| 2 | 70 | 308 |
| 3 | 14 | 110 |
| 4 | 5 | 70 |
| 5 | 1 | 20 |

Across the 92 separately fixed tip pairs there are 1,604 minimal binary clauses, 440 ternary, 85 of size four and four of size five, in addition to the universal single-site exclusions. All site labels in this note and the compressed tables are eight-bit projections: add 256 for the nine-cube vertex in the opposite facet. [All 92 clause lists and their placement IDs](transversals.json.gz)

* For tips 26 and 75 the four alternatives are 329, 354, 378 and 408. The only additional restrictions are that the opposite set cannot contain both 7 and 22, or both 1 and 64.
* For tips 75 and 122 the four alternatives are 562, 563, 564 and 565. The forbidden pairs are $\{64,97\}$ and $\{103,118\}$.
* For tips 69 and 75 the triple $\{1,9,64\}$ is forbidden even though each of its pairs occurs within a compatible opposite-site domain. For tips 88 and 95 one of four minimal five-site sets is $\{11,64,67,69,97\}$. Every proper subset passes the compatibility test for at least one native choice. These minimality statements concern site availability before requiring an entire opposite-facet path.

## Why the clauses are exact

For each curve $i$ with the fixed tips, let $U_i$ be its permissible opposite-site domain. Its native interiors forbid their mirrors. The four mandatory opposite crossings also forbid sites which would create an immediate degree-three vertex or close a cycle upon insertion. For fixed tips these crossing restrictions agree between alternatives. Thus a set $F$ passes this stage for some alternative exactly when $F\subseteq U_i$ for some $i$. The union $U=\bigcup_iU_i$ supplies the common single-site exclusions outside $U$.

Inside $U$, set $D_i=U\setminus U_i$. A forbidden set intersects every $D_i$. Its inclusion-minimal possibilities are the minimal transversals of the family $(D_i)$. For each transversal $T$, add the clause forbidding simultaneous occupation of all vertices in $T$. To generate the family, begin with the empty transversal of the empty list of requirements. When adding one requirement, retain each existing transversal that meets it; otherwise add each of the requirement's sites in turn. Remove strict supersets. This gives precisely the minimal transversals after each step. An empty requirement yields no additional clause because one choice already permits all of $U$. [Generator](transversals.py) · [Earlier relative-complement transversal construction](../../263-distant-family-certificates/README.md)

A second calculation rebuilt all $U_i$ with the Round 332 single-placement admissibility routine. It verified every listed transversal and the compatibility of each one-site deletion from it. It then built reduced ordered Boolean diagrams separately for the explicit union of permissible occupations and for the forbidden clauses. The two roots agree in all 92 cases, including the pair with 35 varying opposite sites. [Independent reconstruction](verify.py) · [Verification by pair](verification.json)

## Combining different tip pairs

Choose exactly one permitted long-tip pair in a group. For each pair take its minimal local clauses and the extra single-site exclusions arising because its site domain can be smaller than the group's union. For each distinct forbidden set $S$ in this combined list, determine **all** pairs allowing $S$ on some native alternative. If all sites of $S$ are selected, the chosen pair must belong to that list. This condition can use one shared Boolean for a list that occurs repeatedly. A clause for which the list is empty is unconditional. Upon fixing each possible tip pair, removing redundant clauses reproduced exactly its separately computed minimal list, including all its extra single-site exclusions.

For all 510 alternatives together, the union has 192 possible opposite sites. The tip-conditioned lists contain 4,340 clauses with repetitions across pairs. Sharing yields 760 distinct forbidden far sets, of which 19 are unconditional in this construction. The provided encoding represents the permitted-pair lists with 183 shared Booleans and **943 compatibility clauses**, given the 92 pair-choice literals and their exactly-one constraint. The native-selector encoding instead uses 14,280 implications forbidding a single extra opposite site for one selected native support. These counts exclude common unit clauses, choice constraints and the path, size and connectivity conditions; no solver-time comparison was performed. [Grouped clauses and membership lists](grouped.json.gz) · [Generation and SAT-clause interface](grouped.py)

Fixing one common tip makes the second-tip indicators themselves serve as the pair-choice literals. The six pairs sharing tip 75 comprise 24 native alternatives. Their shared compatibility stage takes 54 clauses, compared with 312 individual native-selector site implications. The 13 pairs sharing tip 29 comprise 52 alternatives and take 254 such clauses, as do the 13 pairs sharing tip 125.

**Exactly 15 common-tip groups suffice to cover the 92 pairs.** Each 35-edge return has one even and one odd tip. There are 15 even tip sites, so grouping by even tip suffices. The recorded matching contains 15 actual long-tip pairs with no common vertex; each must belong to a different common-tip group. The grouped table also gives an alternative partition into 15 groups obtained by repeatedly choosing the tip incident with the most unassigned pairs. [Matching, partition and counts](grouped.json.gz)
