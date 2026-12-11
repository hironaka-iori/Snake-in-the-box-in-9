# Two deletions at the tips of the designated returns

Fix the same 47-edge marked arm. Of the four tips of the original 34- and 13-edge returns, remove two vertices in total. Removing two at the same tip means removing the first two vertices at that end. The two remaining marked intervals must each belong to a distinct nonterminal native run, and may re-extend. These conditions give ten profiles.

| Distribution | Profiles | Masks per profile | Previously excluded at 191 per profile | Additional masks per profile |
| --- | ---: | ---: | ---: | ---: |
| Both deletions at the same tip | 4 | 8 | 4 | 4 |
| One deletion at each of two distinct tips | 6 | 8 | 6 | 2 |

The union has **38 distinct native occupations**. Ten have the one-cut upper bound of 190, leaving 28 additional native masks. The 28 new masks occur in one profile apiece. In each profile, exactly three native sites outside the retained set avoid all retained internal vertices and every subset of the three occurs.

Of the 38 masks, 25 have only the three marked components. Twelve have an additional isolated native vertex, which is a global endpoint and must cross. In one mask the two vertices 129 and 133 form an additional native edge. This happens when both deletions are on the 129-end of the long return, site 1 is omitted, 129 is restored as a separate vertex, and 133 is added. Exactly one of 129 and 133 crosses. Crossing at neither would disconnect the edge, and crossing at both induces a four-cycle. Consequently every nonterminal native component in these 38 masks is one of the original three marked components. The main arm can itself be nonterminal.

For each mask, both ends of the two designated components must cross, and at least one main tip must cross. Up to reversal, each three-component mask has 40 possible arrangements, each singleton mask has 64, and the two-vertex extra component permits 128. The far-connector enumeration constructs an induced path for all 1,896 arrangements. These realisations establish order feasibility; they do not determine the optimum within the additional masks.

The machine-readable file gives the ordered native components, their mandatory crossing sites, the projected port disjunctions, and all trim-profile memberships for each exact mask. [Classification and construction](two_cuts.py) · [Complete rows](two_cuts.json)
