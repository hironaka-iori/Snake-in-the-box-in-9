# F: bank invariants and searches that forbid them

## Invariants of the archived 191s (stats.py, stats2.py, fib.py, invariants.txt)
Sort the 9 axes by how often the snake crosses them (transition counts).

- **Product structure, I1.** Every archived 191 is a "light/heavy" product:
  - 127 of the 131 classes are **Q5 x Q4**. The 4 least-crossed axes are crossed 19-24 times in total
    (coil: 2,4,8,8 = 22); the 5 heavy axes 26-44 each. The snake visits all 16 Q5-fibres
    (cosets of the heavy Q5) along a light-move word of 19-24 letters. Most fibres hold ONE
    segment of 12-14 vertices, i.e. a (near-)maximum Q5 snake (Q5 max = 14 vertices), and
    the longest heavy run is always 13 moves. A few hub fibres hold (7,1,1) or (8,1) pieces.
    Only 53 distinct light words (up to relabelling/reversal) occur in the bank.
  - The other 4 classes (bank indices 127-130) are **Q6 x Q3**: the 3 least-crossed axes are
    crossed 2+3+7 = 12 times. There are 8 Q6-fibres of 22-25 vertices (Q6 max snake = 27
    vertices), and all 4 share the single light word 010200001012.
- **Domination, I2.** In 127/131 classes, every non-snake vertex has a snake neighbour (no hole).
  The 4 Q6 x Q3 classes have 2-3 holes. Among the 192 non-bank 188-190 classes, 118 have no hole.
- Q7 / Q6 subcube max occupancy (55-57 / 28-31), endpoint parity, and the snakepit degree profile
  do not separate the bank from the non-bank 188-190s. Distances between ends are 3, 5 or 7 (parity forced).
- The non-bank 188-190s from the same annealers: 131 are Q5xQ4, 48 are Q6xQ3 and 13 are neither.
  So the product structure is a property of the whole annealing basin, not only of the 191s.
  Q6xQ3 is common at 190 (48 classes) but rare at 191 (4).

## Forced search (surgF.c, run.sh)
`surgery.c` plus the penalty GAMMA*max(0, L - (sum of the K smallest axis counts)).
BEST lines are written only when the penalty is zero.
Config K/L: A 4/36 and B 4/44 forbid both families. C 3/24 forbids any Q6xQ3 or Q5xQ4.
D 4/30 forbids Q5xQ4 but allows Q6xQ3. E 4/26 forbids only Q5xQ4, with the floor just above the bank range.
All other settings are as in the fleet's `plain` variant (10-min runs, b=4/5, T=0.65/0.90).
