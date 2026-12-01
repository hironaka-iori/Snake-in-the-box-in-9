# Round 296 checkpoint · Paused

At placement 88, two disjoint runs from the marked snake can be joined through vertex 48 or through vertex 305. Fix one of these 81-vertex middles. The construction question is how early its two outer tails must depart from the archived snakes to reach 191 edges or more.

## Eight-vertex prefixes

Round 295 considered 192 distinct shapes obtained by extending one end of either middle by eight vertices from an aligned archived snake. It excluded 148. Round 296 reconsidered the other 44, imposing the earlier exclusions on both tails. The second pass also used the 19 exclusions recorded in the first pass. An exclusion at 191 applies to every longer completion containing the same middle and prefix, since a longer path can be shortened at its free ends while retaining those vertices.

| Joining vertex | Previously open | Newly excluded | Still open |
|---:|---:|---:|---:|
| 48 | 28 | 20 | 8 |
| 305 | 16 | 13 | 3 |
| Total | 44 | 33 | 11 |

The combined count is 181 exclusions among the 192 inherited prefix shapes. The 11 open cases are undecided. Tails that depart from all eligible archived prefixes before eight vertices lie outside the catalogue. [Round 295 catalogue and results](../295-short-connectors/README.md) · [Round 296 decisions and proof references](prefix-191.jsonl)

## How many donor vertices must change?

Take the 191 vertices of the labelled 190-edge donor 190-153 as the reference set. In this fixed alignment, the saved decisions imply that any completion of at least 191 edges through the prescribed middle must omit at least 13 donor vertices through vertex 48, or at least 17 through vertex 305. The calculation allows both tails to change and imposes the prefix exclusions necessary at 191. It excludes every otherwise eligible candidate of at least 190 edges that omits at most 12 or 16 donor vertices, respectively. These bounds apply to this donor and the indicated middles. [Omission decisions](donor-loss-190.jsonl) · [Encoding](overlap.py)

## Evidence and resumption

The decision records contain successful certificate replays for all 33 new prefix exclusions and all seven donor-omission exclusions. The separate [independent reconstruction and replay](audit.py) is pending. The [arm search](regrow.py) and [pattern-transfer calculation](patterns.py) are saved and have not been run. The exploratory bridge decisions at [185 edges](roots-185.jsonl) and [190 edges](roots-190.jsonl) settled neither bridge. This round produced no new snake. The manuscripts remain at the completed Round 295.

On resumption, run the independent audit first, then use the prepared arm search to change the tails of the explicit 190-edge example through vertex 48. Check any longer construction directly from its vertex sequence. [Marked route](../../further-research/routes/ACTIVE.md)
