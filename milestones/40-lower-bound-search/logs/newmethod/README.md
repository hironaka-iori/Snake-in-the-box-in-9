# Symmetry-constrained search (Dec 2026)

Result: no 192. The method re-finds 191s, but every one is already in work/bank9.json.

- `src/sym2.c` (`bin/sym2c`): snakepit annealing on vertex sets invariant under a
  fixed-point-free involution of Q9. The involution has K coordinate transpositions
  and J flipped fixed coordinates ("class K:J"). A path and its image are joined
  asymmetrically, with exhaustive end extension; `-cb` turns on a symmetric-coil mode.
- `src/symdef.c` (`bin/symdef2`): the same search with a soft symmetry penalty
  `-mu`, which allows a few asymmetric defect vertices.
- `src/symdef_run.sh`: 300 s runs. `src/coil_scan.sh`: a census of symmetric coils.

## Findings
- Class 2:2 (the class of the bank's 192 coil) reached 191 in 6 of 22 runs, for
  mu from 0.2 to 0.75. All 24 distinct 191 classes it found are already in the bank.
  It also found 110 distinct 190 classes that are not in the bank.
- About 12 runs sampled other classes. Their best single snake was 188.
- The coil census is incomplete: 9 of 30 classes, with no symmetric coil of 190 or more.
- Every 191 written was checked with src/check.py 9.

Snake output is in symdef_found*.out and calib_classes.txt; run summaries are in *_summary.txt.
