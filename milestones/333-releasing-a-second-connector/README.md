# Round 333. Which second connector should be rebuilt?

**The four longer-return placements that attained 185 in the one-connector construction all have exact maximum 187 when the whole opposite facet is free.** These are indices 378, 408, 563 and 565 in the native catalogue. The new constructions and exclusions cover 408, 563 and 565. The earlier 378 result is used in the proof for 408. [Native catalogue](../331-rebuilding-the-longer-return/maximum-59.json.gz) · [Earlier maximum for 378](../332-escaping-the-native-exchange-component/target/README.md)

Keep exactly four native components. The marked donor arm runs from 133 to 201, and the other arm from 42 through 34 to 36. The designated short return is the unique 13-edge path in the smaller native compartment. The designated long return is the selected 35-edge path. Both returns must cross at each end. The order and orientations of all components and the two global endpoints are free. Where a connector is retained, every vertex of its ordered interval must occur. Since these vertices already induce a path and meet both native tips, this forces the interval up to reversal.

## Two ways to keep a connector

For both 563 and 565 the maxima are as follows. An intact connector means the full opposite interval of the aligned parent with opposite support 507, from Orland and co-authors' record 100. Neither outer end is pinned.

| Prescribed opposite interval | Exact maximum | Evidence of attainment |
|---|---:|---|
| All 26 vertices from 457 to 417 | 185 | [563](../332-escaping-the-native-exchange-component/surgery/witness-185-c3074ed20a.json) and [565](../332-escaping-the-native-exchange-component/surgery/witness-185-ba61c8b1d9.json) |
| All 20 vertices from 434 to 378 | 187 | [563](witness-187-0363ad0f22bb.json) and [565](witness-187-daa3e2199931.json) |
| None prescribed | 187 | The preceding two 187-edge paths and [another at 565](witness-187-b495ed51e109.json) |

For 563, start from the 185-edge path in the first row. Delete 280, 322 and 385. Add 256, 328, 332, 334 and 481. One connector formerly ended with 384, 385, 417. Its new end is 384, 256, 258, 266, 298. This joins the marked arm to the arm starting at 42. The former tail from 292 to 480 continues through 481 and 417 to the short return. The connector from 434 to 378 still takes the path to the longer return. At the far end, the path crosses from 75 to 331 and finishes at 284. These changes turn an outer tail into an internal connector and move the global endpoint. [Exact changes relative to the 191-edge parent and independent checks](comparison/witness-replay.json)

## Why a longer completion is impossible in these placements

For 563 and 565 a single decision excludes at least 188 edges with unrestricted opposite vertices. Requiring the 457–417 interval excludes at least 186. Opposite sites are Boolean choices. The selected native return decides which opposite mirrors are available and which must be crossings. Each used vertex has degree one or two, exactly two have degree one, and each colour class contains at least half the required total rounded down. For an even edge threshold the combined size is imposed separately. Face restrictions and cycle clauses exclude only sets impossible in an induced path. Any snake meeting the threshold satisfies these necessary conditions. This argument applies directly to longer snakes, even when taking a prefix would remove a required return. [Model and cycle handling](../332-escaping-the-native-exchange-component/target/README.md) · [Connector constraints and reconstruction](free.py)

For 408 the [187-edge witness](witness-187-38df515d4d7a.json) attains the same maximum. Placements 408 and 378 have the same two long tips, 26 and 75. Native site 1 is interior at 378 and absent at 408. The only opposite site allowed at 408 but forbidden at 378 is its mirror 257. Without 257, substituting the 378 path for the 408 path preserves every crossing and the length, so the earlier upper bound applies. With 257 required, the new refutation excludes 188 edges and above. [Transfer and available sites](geometry/README.md)

Eight compressed LRAT files are saved. Each checked decision is linked to its regenerated clause set and second proof replay. The unarchived preliminary decisions supply no exclusion. Run the project guard with this directory and arguments `free --replay` to repeat the certificate check. The inventory also verifies the correspondence between the thresholds and the attaining paths. [Proof inventory](inventory.json) · [Generation records](results.json) · [Independent verification of the paths and lower-dimensional examples](comparison/README.md)

## Lower-dimensional comparison and next family

In a seven-cube example the native occupation is fixed. Keeping the entire connector from 51 to 34 permits 50 edges, whereas keeping either of the other two connectors limits the length to 49. In the eight-cube, replacing one connector and allowing both tails to grow gives 97 from 96. A second connector change gives Carlson's 98. The two stages keep all seven native runs. [Examples and exact restricted maxima](comparison/README.md)

The unrestricted nine-cube interval remains $191\le a(9)\le230$. The next construction varies the longer return over the other placements outside the original exchange component, with 42 present and 193 absent. It allows every opposite site and both ends to change. [Contributor updates](sources/README.md) · [Papers](manuscripts.json) · [Active route](../../further-research/routes/ACTIVE.md)
