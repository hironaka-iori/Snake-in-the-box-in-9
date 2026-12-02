# Coordinate face occupancy in the actual paths and coil

A coordinate face of dimension \(d\) is saturated at \(2^{d-1}\) occupied vertices. One short means exactly one fewer vertex. The archive path counts treat cube isometries and path reversal as equivalent. A visit run is a maximal sequence of consecutive vertices inside the face. For an induced path its run lengths are precisely the component sizes of the induced forest in that face. The coil uses cyclic order, so a run may cross the listed endpoint.

## Which witnesses attain saturation?

| Collection | Edges | Witnesses | Saturated 4-face | Saturated 5-face | Saturated 6-face | Saturated 7-face | Saturated 8-face |
|---|---:|---:|---:|---:|---:|---:|---:|
| Round 248 donors in \(Q_8\) | 96 | 11 | 11 | 4 | 0 | 0 | 0 |
| Round 248 donors in \(Q_8\) | 97 | 3 | 3 | 1 | 0 | 0 | 0 |
| Round 248 donors in \(Q_8\) | 98 | 1 | 1 | 1 | 0 | 0 | 0 |
| Round 267 donors in \(Q_8\) | 98 | 1 | 1 | 1 | 0 | 0 | 0 |
| Round 267 donors in \(Q_8\) | 97 | 7 | 7 | 3 | 0 | 0 | 0 |
| Round 267 donors in \(Q_8\) | 96 | 434 | 434 | 246 | 0 | 0 | 0 |
| Historical donors in \(Q_8\) | 97 | 18 | 18 | 8 | 0 | 0 | 0 |
| Archived snakes in \(Q_9\) | 191 | 131 | 131 | 131 | 0 | 0 | 0 |
| Published coil in \(Q_9\) | 192 | 1 | 1 | 1 | 0 | 0 | 0 |

## Peak occupancy within each witness

Each entry gives the range of the largest occupied face found within each individual witness. Full counts at every occupancy, including empty faces, appear in the [face histograms](histograms.json).

| Collection | Edges | \(d=4\) | \(d=5\) | \(d=6\) | \(d=7\) | \(d=8\) |
|---|---:|---:|---:|---:|---:|---:|
| Round 248 donors in \(Q_8\) | 96 | 8 | 15–16 | 28–30 | 52–54 | 97 |
| Round 248 donors in \(Q_8\) | 97 | 8 | 15–16 | 29–30 | 54 | 98 |
| Round 248 donors in \(Q_8\) | 98 | 8 | 16 | 30 | 55 | 99 |
| Round 267 donors in \(Q_8\) | 98 | 8 | 16 | 30 | 55 | 99 |
| Round 267 donors in \(Q_8\) | 97 | 8 | 15–16 | 29–30 | 54–55 | 98 |
| Round 267 donors in \(Q_8\) | 96 | 8 | 15–16 | 28–31 | 51–55 | 97 |
| Historical donors in \(Q_8\) | 97 | 8 | 15–16 | 27–28 | 51–52 | 98 |
| Archived snakes in \(Q_9\) | 191 | 8 | 16 | 28–31 | 55–57 | 103–106 |
| Published coil in \(Q_9\) | 192 | 8 | 16 | 29 | 56 | 104 |

## Components of the dense faces

Counts below refer to faces across the specified collection. A component count written as a range summarises all observed values. The full joint component-size partitions, their multiplicities, all per-witness occupancy histograms and an attaining face in each nonempty category are retained in the [literal witness profiles](per-witness.json.gz).

| Collection | Edges | Face dimension | Saturated faces | Components in a saturated face | Longest run observed | One-short faces | Components in a one-short face | Longest run observed |
|---|---:|---:|---:|---|---:|---:|---|---:|
| Round 248 donors in \(Q_8\) | 96 | 4 | 902 | 1–8 | 8 | 3536 | 1–7 | 7 |
| Round 248 donors in \(Q_8\) | 96 | 5 | 16 | 4–16 | 5 | 136 | 4–15 | 8 |
| Round 248 donors in \(Q_8\) | 97 | 4 | 299 | 1–8 | 8 | 969 | 1–7 | 7 |
| Round 248 donors in \(Q_8\) | 97 | 5 | 1 | 8 | 2 | 69 | 4–15 | 8 |
| Round 248 donors in \(Q_8\) | 98 | 4 | 112 | 1–8 | 8 | 332 | 1–7 | 7 |
| Round 248 donors in \(Q_8\) | 98 | 5 | 1 | 8 | 2 | 30 | 4–15 | 8 |
| Round 267 donors in \(Q_8\) | 98 | 4 | 112 | 1–8 | 8 | 332 | 1–7 | 7 |
| Round 267 donors in \(Q_8\) | 98 | 5 | 1 | 8 | 2 | 30 | 4–15 | 8 |
| Round 267 donors in \(Q_8\) | 97 | 4 | 730 | 1–8 | 8 | 2266 | 1–7 | 7 |
| Round 267 donors in \(Q_8\) | 97 | 5 | 5 | 6–8 | 5 | 174 | 4–15 | 8 |
| Round 267 donors in \(Q_8\) | 96 | 4 | 40579 | 1–8 | 8 | 130486 | 1–7 | 7 |
| Round 267 donors in \(Q_8\) | 96 | 5 | 465 | 4–16 | 5 | 7534 | 3–15 | 8 |
| Round 267 donors in \(Q_8\) | 96 | 6 | 0 | — | — | 2 | 16 | 2 |
| Historical donors in \(Q_8\) | 97 | 4 | 1367 | 1–8 | 8 | 6158 | 1–7 | 7 |
| Historical donors in \(Q_8\) | 97 | 5 | 9 | 6–8 | 5 | 152 | 4–8 | 7 |
| Archived snakes in \(Q_9\) | 191 | 4 | 43290 | 1–8 | 8 | 138509 | 1–7 | 7 |
| Archived snakes in \(Q_9\) | 191 | 5 | 2837 | 4–16 | 5 | 6576 | 4–15 | 8 |
| Archived snakes in \(Q_9\) | 191 | 6 | 0 | — | — | 10 | 12 | 5 |
| Published coil in \(Q_9\) | 192 | 4 | 344 | 2–8 | 5 | 1042 | 1–7 | 7 |
| Published coil in \(Q_9\) | 192 | 5 | 28 | 4–8 | 5 | 32 | 4–8 | 5 |

Loops over free-coordinate masks enumerate all faces exactly once. The occupancy totals were checked against the number of faces and incidence counts per witness. Every input path and every cyclic edge of the coil was verified directly from its vertices. [Enumeration](census.py) · [Overlaps between collections](source-overlap.json)
