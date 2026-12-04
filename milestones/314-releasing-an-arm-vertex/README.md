# Releasing an obstructing outer-arm vertex

Removing one internal vertex from an outer arm allows the three resulting gaps to be filled by arbitrary induced paths. A 90-edge donor in the eight-cube recovers Carlson's 98-edge snake, and a 181-edge nine-cube donor recovers a 191-edge snake. Exhausting the possible two-connection decompositions of those same targets certifies that their respective donors cannot recover them by translating an interval alone, even up to cube isometry and reversal. [Inverse construction and certificates](inverse/README.md)

The forward search covers all 3,958 even donors obtained in Round 313, all translations of weight at least two, and every internal exterior deletion. The maximum after reconnecting all three gaps is 190 edges. When the erased vertex is needed to remove a contact at a translated endpoint, the maximum falls to 184. All three classes reproduce a 13-edge optimum on five-dimensional controls. [Counts and maxima](checkpoint.json) ﾂｷ [Contact criterion](theory/README.md)

In a separate search, translating an interval of a 190-edge donor by one coordinate inserts two steps. Retaining every other vertex of this walk leaves 96 or 97 positions to choose freely. The exact criterion for these choices excludes 192 from every recorded 190-edge donor and gives 98 from four of the eleven 96-edge donors in the eight-cube. [Proof and enumerations](parity/README.md)

For all 131 archived 191-edge donors, even the retained pieces already have an unwanted contact after any one exterior release. On the 1,042 archived 190-edge donors, only two layouts pass this restriction, and neither admits a connecting path. This exclusion allows arbitrary connector lengths for the prescribed translation geometry. [Archive proof and counts](theory/README.md)

The next search uses the 26,764 shorter even donors discovered by inverting the three-connection construction on archived 190-edge snakes. The unrestricted project bounds remain $191\le a(9)\le230$. An independent rebuild of the contributor's full upper-bound proof is pending.
