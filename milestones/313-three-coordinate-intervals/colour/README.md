# Redrawing three coordinates of an interval lift

Translate a one-coordinate interval as in Round 312, inserting both end steps. Select every placement where all defective nonconsecutive pairs can be met at one chronological position. For each such walk choose three coordinates and redraw them at every position. The other coordinates and the full chronology are prescribed. The [four-colour equivalence](../../306-joining-interior-segments/colour/README.md) decides whether an induced path is available.

| Donors | Candidate walks | Choices of walk and three axes | Immediate equality conflict | Other uncolourable graphs | Unresolved |
|---|---:|---:|---:|---:|---:|
| All 1,042 archived 190-edge paths | 839 | 70,476 | 59,555 | 10,921 | 0 |
| All 131 archived 191-edge paths | 4 | 336 | 294 | 42 | 0 |

There is no 192- or 193-edge completion within these two rows. In the eight-cube, donor 0 of the eleven 96-edge paths gives a 98-edge completion. The two inserted steps are at the final site, the translation mask is 2, and the three free bits have mask 11. The stored 99 vertices were checked over all 4,851 unordered pairs. The positive-control search stopped at its first construction. [98-edge path](trace-eight96-0-11-d-1-100000.json) · [190-edge placements](trace-near190-0-1042-d-1-100000.json) · [191-edge placements](trace-records-0-131-d-1-100000.json)
