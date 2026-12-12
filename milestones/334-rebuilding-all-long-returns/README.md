# Round 334. Rebuilding the longer return with both global ends free

**The exact maximum is 191 edges for the 968 candidate native occupations containing 42 described below.** This is a maximum over their union. The [attaining path](../332-escaping-the-native-exchange-component/archive/witness-191-5f011d52cdb6.json) comes from record 100 of Orland and co-authors, aligned with longer return 569. An independent check verified all 192 distinct vertices, the adjacency condition for each of their 18,336 unordered pairs and both prescribed returns. [Coverage and attainment](geometry/coverage.md)

## Hypotheses

In the native facet numbered 0 to 255 keep the [two marked intervals](../331-rebuilding-the-longer-return/census.json) of 12 and 35 edges, from 34 to 36 and from 201 to 133. Include 42, a neighbour of 34. Deleting the closed native neighbourhoods of the two intervals leaves components of 18 and 59 vertices. In the first require the [unique 13-edge return](../331-rebuilding-the-longer-return/maximum-18.json.gz) and in the second any of the [858 distinct 35-edge returns](../331-rebuilding-the-longer-return/maximum-59.json.gz). Both designated returns are nonterminal, crossing to the opposite facet at both tips. The marked intervals may grow, additional native components are allowed, and the opposite facet, order and orientation of the runs and global endpoints are free.

A native interior and a crossing tip of a designated return already have degree two. Enumerating extra sites that avoid them leaves only the possible extension 193 at 201 and a few sites isolated in the native facet. A native singleton can occur only at a global endpoint, since it has only one possible neighbour on the path. Two separate counts give the same catalogue. [Full classification](geometry/extra.md)

| Native occupation with 42 | Count | Exclusion of every length at least 192 |
|---|---:|---|
| No 193 or singleton | 858 | Five earlier placements and 65 new group refutations |
| With 193 and without singletons | 24 | Seven Round 332 group refutations |
| One or two singletons, without 193 | 44 | Pinned opposite endpoints after deletion |
| One or two singletons, with 193 | 42 | Pinned opposite endpoints after deletion |

For the first row, 510 placements lie outside the earlier native exchange component. Rounds 332 and 333 cover 378, 383, 408, 563 and 565. At 408, when vertex 257 is absent, exchanging 64 for 1 transfers the entire opposite occupation to 378. The separate 408 refutation assumes 257 present. The 36 new outside groups account for the other 505 placements. A further 29 groups cover all 348 placements inside the component. The initial timed-out group contributes nothing to the proof. [Decisions](decisions.json) · [Coverage by placement](geometry/coverage.json)

For either of the last two rows, delete the one or two native singletons. The resulting path must have at least 191 or 190 edges respectively. The opposite mirror of each deleted singleton must be an endpoint. Conversely the singleton or singletons can be appended to these ends without introducing a chord. Fifteen further group refutations with the required endpoints exclude these possibilities. [Reductions](endpoints.py) · [Decisions](endpoints.json) · [Independent coverage](geometry/end-audit.json)

## Proof and replay

Choose a native alternative by a Boolean selector. Its crossing tips must have occupied mirrors. Opposite vertices which would force a chord, a cycle through a retained run or degree above two are unavailable. On the opposite facet enforce degrees one or two, count exactly two endpoints across both facets and impose the necessary total and colour class sizes for the target. For example, the first row has 100 native vertices, 50 of each colour. At least 192 edges require at least 93 opposite vertices, including at least 46 of each colour. These are necessary inequalities at every greater length, even if truncation would remove a required return. The additional face and cycle restrictions are necessary for any induced path. No new refutation needed an iterative cycle cut. The [independent calculation](geometry/coverage_formulas.py) reconstructs the formula dimensions and the [audit](geometry/coverage.py) compares the allowed opposite vertices for every placement. [Encoding](../332-escaping-the-native-exchange-component/target/model.py) · [Group selection](search.py)

The search trimmed and checked each LRAT proof. The published [certificates](certificates) preserve the ordered clause additions without their hints and include deletions of derived clauses. Each was checked again as a DRUP proof by DRAT-trim with `-I -U -w` after regenerating the formula and matching its SHA-256 digest. The [inventory](compact.json) links each original proof to the compressed proof, number of additions, checker digest and replay result. The original LRAT files are intermediate data. Only verified decisions count. Interrupted jobs in the [run history](runs) can end without a completion receipt. [Conversion and verification](compact.py) · [Checker source](../../work/keep96/vendor/drat-trim/drat-trim.c)

From the repository root, with the project checker installed as `work/share-wheels/drat-trim.exe`, replay ten certificates at a time under the project limits. Increase the offset in steps of ten through 70.

```powershell
python -B milestones/326-rebuilding-two-connectors/guard.py --folder milestones/334-rebuilding-all-long-returns bounded replay --offset 0 --count 10
```

## Construction consequence

When the tips of the longer return are fixed, the [compatibility calculation](geometry/README.md) gives exact restrictions on the opposite sites for the 510 outside placements. Among 92 tip pairs, 72 require only single-site and pairwise prohibitions for this part of the problem. The rest can require prohibitions involving up to five sites.

The [archive constructions](near/README.md) show that reducing the short return to 12 edges permits 188 edges at 378 and 408. The 13-edge return limits both to 187. Inserting the longer short return into the 188-edge examples at 378 would give vertex 417 three neighbours, namely 161, 385 and 481. Changing the crossing from 161 to 180 avoids that obstruction. The next search keeps these two marked arms, tries all eleven 12-edge paths in the smaller compartment and allows fresh opposite connectors and two moving ends.

Alternatively, keeping both maximum returns and omitting 42 leaves 968 further candidate occupations. The [square exchange](geometry/extra.md) now reduces any possible improvement there to paths containing 290 as a nonterminal vertex and omitting 298. The unrestricted bounds remain $191\le a(9)\le230$. [Collaborator review and scope of the upper proof](../333-releasing-a-second-connector/sources/README.md) · [Manuscripts](manuscripts.json) · [Active route](../../further-research/routes/ACTIVE.md)
