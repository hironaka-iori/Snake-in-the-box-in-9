# Four nonadjacent paths in an eight-cube

**The sharp maximum is 102 vertices.** Split an eight-cube into two seven-cubes by one coordinate. Choose a five-face in each half, with identical fixed values on two further coordinates. In each half take a 13-edge path in the five-face and a second induced path anywhere in that half. Require all four paths to be pairwise disjoint, with no edge between different paths. If the two other paths have lengths $a,b$, then

$$a+b\le 72.$$

Equality occurs for $(35,37)$, $(36,36)$ and $(37,35)$. There are 12 arrangements after normalizing the first short path, falling into four symmetry classes. All 12 sets of four ordered paths are included in the [census](chambers.json) under `maximal`. The total number of occupied vertices is $14+14+(a+1)+(b+1)$.

With the two short paths from the [marked route](README.md), including vertex 42, the sharp maximum is **101 vertices**. Both longer paths are free. Exactly 1,496 arrangements attain this maximum with the indicated short paths fixed. The orders of their lengths are $(34,37)$, $(35,36)$, $(36,35)$ and $(37,34)$, with counts 90, 658, 658 and 90 respectively.

## Why only 17 positions of the two short paths matter

Write the eight-bit label as a five-bit label, two cell bits and a half bit. The half bit is bit 7 and the cell bits are bits 6 and 5, in that order. Both short paths use cell $01$. Bits are numbered from zero.

Enumerate induced paths in the five-cube. At a path with last vertex $u$, the available set consists of all unused vertices having no neighbour on the path except possibly $u$. A next vertex can be any available neighbour of $u$. After choosing it, erase all available neighbours of $u$, including the chosen vertex. The invariant then holds for the longer path. Start at every vertex and record only orders whose first label is smaller than the last.

The 1,317,952 oriented paths have maximum length 13. There are 15,360 maxima up to reversal. Enumerating the $2^5\cdot 5!=3,840$ translates and coordinate permutations of each new representative partitions these supports into four orbits, each of size 3,840. The representatives in `shapes` in the [census](chambers.json) are numbered 0 through 3. Each has closed neighbourhood equal to the entire five-cube.

After fixing the first short path, the second must have disjoint five-bit support, since an overlap would give an edge between the paths. The four representatives have respectively 1, 6, 4 and 6 such partners. In fact the same disjointness is necessary even when examining arbitrary snakes containing two such intervals. Any shared label would have to be a tip in both intervals, by the degree bound. The enumeration checks that no pair of optimal paths overlaps solely at common tips.

Each short-path support has trivial stabilizer on the five coordinates. Thus the first path has a unique normalization and no further identification is made among the possible positions of its partner. Both marked short paths have shape 0, hence their relative position is unique up to isometry.

## The 68 available sites

For a short path with five-bit support $P$, none of cell $01$ remains available to the other path in the same half. In both adjacent cells $00,11$, precisely the 18 labels outside $P$ remain. All 32 sites of the opposite cell $10$ are available. The short path in the other half rules out no further site. The resulting graph is

$$
C(P)=\big((Q_5\setminus P)\times\{00,11\}\big)
\cup\big(Q_5\times\{10\}\big).
$$

The [C enumerator](chamber.c) applies the same recurrence to each of the four possible graphs and visits 21,189,341,568 oriented paths in total. The table counts paths up to reversal.

| Short shape | 33 edges | 34 edges | 35 edges | 36 edges | 37 edges |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 44,926 | 11,700 | 2,302 | 326 | 22 |
| 1 | 16,626 | 2,310 | 378 | 48 | 14 |
| 2 | 20,742 | 2,452 | 218 | 16 | 4 |
| 3 | 21,300 | 2,946 | 336 | 42 | 8 |

There is no longer path. Hence every pair attaining a sum of at least 70 uses two entries from this table.

## Pairing the halves

Two long paths have no edge between them exactly when their seven-bit supports are disjoint. For each of the 17 short-path placements, the [pairing code](chambers.py) transforms the upper catalogue to its required position. For each seven-bit site it records the set of upper paths that contain that site. Starting with all upper paths of the requested length, remove these sets for every site on the chosen lower path. The surviving indices are precisely the compatible choices.

Testing the sums from 74 downwards gives a maximum of 70 at eight short-path placements, 71 at seven and 72 at two. The two positions reaching 72 both use shape 3 in each half. Their numbers of maximizing arrangements are 2 and 10. Since the first short path can be put in 3,840 positions, the count before normalizing it is $12\cdot 3,840=46,080$ for fixed labelled cells. Reversals of the individual paths are identified throughout.

In each of the 12 maximizing arrangements there are exactly four sites outside the four paths which touch no interior. All four are isolated from each other and from the four paths. Any additional native site in a nine-cube completion must therefore be a global endpoint, with its opposite mirror occupied. There can be at most two such sites.

## Reducing the extension problem

Two isometries suffice for the next reduction. Exchange the seven-cubes, applying the inverse five-coordinate map of the upper short path to renormalize the new lower path. Alternatively swap bits 5 and 6 and complement both. The latter map fixes the short cell. The program checks both permutations on all eight-cube edges and checks the partition of the arrangements by their images.

At sum 71 the possible length pairs are $(34,37)$ and $(35,36)$ in either order. All 17 relative positions together give 2,008 normalized arrangements, including those in positions which also allow 72. These split into 502 sets of four. The [representative list](sum71.json.gz) stores the four paths for one member of each set. Checking containment at 71 also covers 72, since one may delete a last vertex of either long path while retaining the original snake as a completion.

## Occurrence in the archive

The [survey](archive.py) checks all unordered pairs of vertices on each of the [131 archived 191-edge snakes](../../work/bank9.json). An interval of 13 edges in a five-face uses five coordinate directions and determines its supporting face. Exactly 127 snakes have at least one such interval. Every one of the 829 intervals has shape 0. Exactly 126 snakes have an adjacent pair and there are 303 pair occurrences.

For each pair there are three choices of a containing eight-face. Delete the short intervals and their neighbours and read the longest remaining interval in each half. Their lengths sum to at most 70, even before testing mutual nonadjacency. In all 27 cases attaining 70 the two 35-edge intervals are nonadjacent. One example is archive index 16. The short intervals start at positions 2 and 98, the long intervals at 42 and 138, and the fixed coordinate of the eight-face is bit 6. All positions are zero-based.

## Reproduction

Use Python 3.11 and a C compiler with unsigned 128-bit integers, such as GCC or Clang on x86-64. From this directory on Windows run

```powershell
gcc -O3 -march=native -std=c11 chamber.c -o chamber.exe
python -B chambers.py chamber.exe
python -B archive.py
```

The first Python command regenerates the four complete counts, 17 position profiles, all 12 maximizing arrangements and the 502 representatives. It compares both saved files, checking the uncompressed representative data byte for byte.
