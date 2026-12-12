# Round 336. Removing the extension through vertex 42

**The exact maximum over all 1,936 candidate native occupations containing the two marked arms and both longest nonterminal returns is 191 edges.** This includes both choices at 42 and every compatible extension at 193. The [191-edge attaining path](../332-escaping-the-native-exchange-component/archive/witness-191-5f011d52cdb6.json) is the aligned record 100 of Orland and co-authors, with longer return 569. Its native sites include 42. For the subfamily omitting 42, the [189-edge construction at 392](../332-escaping-the-native-exchange-component/recombined-none-spliced-392-189.json) and the upper proof leave the interval 189 to 191. [Independent path, archive and coverage checks](geometry/README.md)

## Hypotheses

In the native facet 0 to 255 prescribe the 12-edge arm from 34 to 36 and the 35-edge arm from 201 to 133 as subpaths. Retain the unique 13-edge return in the smaller native compartment and any of the 858 length-35 returns in the larger one. Both returns must cross to the opposite facet at both tips. Extra native vertices are allowed. Both global endpoints, the order and orientation of the runs and every opposite vertex are free. The [classification](../334-rebuilding-all-long-returns/geometry/extra.md) gives precisely 968 candidate occupations for each choice at 42. [Round 334](../334-rebuilding-all-long-returns/README.md) settled all those with 42.

## The remaining square

Take a candidate without 42 of any length at least 192. Native 42 touches only 34 among the occupied native vertices. The opposite mirrors of 34 and 42 are 290 and 298. If both are absent, append 42 to 34. If both are present, replace $34,290,298$ by $34,42,298$. If only 298 occurs, start the path at 34, delete the predecessor of 298, reverse the preceding prefix and join 34 through 42 to 298. The deleted predecessor cannot be a required crossing or the mirror of an isolated native endpoint, since none of these projections is a neighbour of 42. If 290 alone occurs as a global endpoint, replace it by 42. Each operation gives an equally long or longer path in the corresponding excluded class with 42.

It therefore suffices to require **290 present and nonterminal and 298 absent**. These conditions impose three clauses on opposite occupation. For an isolated native site, remove the site and prescribe its mirror as a global endpoint. Removing one or two such sites preserves the three clauses. This reduces the required edge threshold to 191 or 190 respectively. Conversely, appending the isolated sites restores the original length. The models impose lower bounds on the total and both colour counts, so the exclusions hold at all greater lengths with these same conditions. [Grouped search](residual.py) · [Square and endpoint audit](geometry/audit.py)

| Occupation without 42 | Earlier coverage | Fresh coverage | Total |
|---|---:|---:|---:|
| Four runs without 193 | 40 | 818 | 858 |
| Four runs with 193 | 24 | 0 | 24 |
| One or two isolated native endpoints | 0 | 86 | 86 |

The [inherited cases](geometry/inherited.json) with neither extension use the exact labelled native supports of Rounds 329 and 330. Those with 193 use Round 332, including its separate dependencies when the square reduction is invoked. The [74 new decisions](results.json) consist of 59 groups without isolated vertices and 15 with prescribed opposite endpoints. The [independent audit](geometry/coverage.json) recomputes the available sites, formula dimensions and coverage. Each fresh refutation was trimmed and verified in LRAT form and its compact version checked by DRAT-trim against a regenerated formula of the same digest. [Compact proof inventory](compact.json) · [Certificates](certificates) · [Run records](runs)

To repeat the compact verification, increase the offset in steps of ten through 70.

```powershell
python -B milestones/326-rebuilding-two-connectors/guard.py --folder milestones/336-removing-the-native-extension bounded publish --replay --offset 0 --count 10
python -B milestones/336-removing-the-native-extension/geometry/audit.py --complete
```

## Shortening the longer return

With exactly the four native runs, 42 present, 193 absent and both designated returns nonterminal, shorten the longer return to 34 edges. The [catalogue and construction argument](next/README.md) give 3,580 choices. Among them 1,316 can be extended at one native tip. A 192-edge construction must avoid the opposite mirror of each possible extension site. Otherwise exchanging the crossed old tip's mirror for the new native tip would produce a 35-edge nonterminal return at the same total length.

Relative to each of the four opposite occupations of the eight archived 189-edge examples, any such improvement requires deleting at least three old opposite sites and adding at least six. For each parent the forced omissions eliminate 3,003 choices within the two-deletion budget. Excess degree eliminates 548 and an exhaustive search with arbitrary opposite additions eliminates the last 29. The insertion count follows since the native occupation stays at 99 and the path must gain at least three vertices. [Complete calculation](next/whole-family-two-omissions.json.gz) · [Independent witness replay](next/verification.json)

All eight parents use longer tip 82. Rebuild all opposite connections and both ends for longer returns 1645, 1652, 2641 and 2643, then vary the other tip and interior. Alternative returns 1621 and 1654, neither extendable natively, have [184-edge](next/witness-184-long34-1621.json) and [183-edge](next/witness-183-long34-1654.json) constructions. The unrestricted bounds remain $191\le a(9)\le230$. [Manuscripts](manuscripts.json) · [Active route](../../further-research/routes/ACTIVE.md)
