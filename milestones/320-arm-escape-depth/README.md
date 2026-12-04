# Round 320 · How far a long snake must shorten

**Starting from any of the 1,173 archived nine-dimensional snakes of 190 or 191 edges, reaching a 192-edge snake by endpoint deletions, endpoint extensions and terminal-arm transpositions requires an intermediate snake of at most 179 edges.** The same requirement holds for reaching a 190- or 191-edge shape outside the archive. The complete search at floor 180 contains 801,464 shapes. Its longest snakes have 191 edges. This is a restriction on constructions from the archive. The existence of a 192-edge snake remains open. [Complete closure and proof](depth.md)

A *shape* identifies a path up to cube isometry and traversal reversal. A *floor* is the minimum length permitted after each individual move. An endpoint move adds or deletes one vertex at either end. An arm transposition fixes a chosen pivot vertex and exchanges two coordinates on one side of the pivot, with the axes measured relative to that vertex. Every intermediate path must be induced. [Move definition and admissibility proof](../319-regrowing-reconstructed-arms/README.md)

## The floor-window theorem

Fix a floor $f$ and take a union of whole connected components of the allowed move graph at that floor. An induced path of length $L\ge f$ belongs to this union if and only if **one** of its consecutive $f$-edge windows belongs. This also holds with **every** in place of **one**. To reach any given window, delete the unwanted vertices from the two ends, staying at or above $f$. Reverse those deletions to recover the original path. Each intermediate is a subpath of the same induced path.

At $f=180$, the 801,464-shape closure contains **211,706 distinct 180-edge windows**. Thus a proposed 192-edge snake must avoid these shapes in **all thirteen** of its consecutive 180-edge windows, even if it was constructed by a different method. If any window matched, growing it to the proposed snake would place that snake in the enumerated closure. This exclusion gives no existence conclusion for paths whose windows all pass the filter. The same reasoning applies to every 190- or 191-edge shape outside the archive. [Length-by-length counts](bank-floor180-incremental.json) · [Canonical word certificates](bank-floor180-incremental.moves.gz)

| Floor | All reachable shapes | Reachable 189-edge shapes | Reachable 190-edge shapes | Reachable 191-edge shapes |
|---:|---:|---:|---:|---:|
| 184, Round 319 | 46,129 | 2,234 | 1,042 | 131 |
| 183 | 102,113 | 2,294 | 1,042 | 131 |
| 182 | 155,308 | 2,355 | 1,042 | 131 |
| 181 | 522,072 | 2,728 | 1,042 | 131 |
| 180 | 801,464 | 2,767 | 1,042 | 131 |

## Connections among the 131 record shapes

At floor 180 the record shapes occupy **26 components**. Their sizes in record shapes are 72, 6, six groups of 4, eleven groups of 2, and seven singletons. Of the 8,515 unordered pairs of distinct records, 2,618 pairs can be connected while keeping at least 180 edges. Each of the other 5,897 pairs requires a visit to length 179 or below. The four records in the smaller archive family, numbered 127–130, lie in four separate singleton groups at this floor. A singleton here means a component containing one record. It may contain shorter paths. [Memberships, multiplicities and attaining chains](components-bank-floor180-incremental.json)

| Floor | Components containing a record | Record pairs first connected at this floor |
|---:|---:|---:|
| 191 | 92 | 45 |
| 190 | 66 | 62 |
| 189 | 52 | 219 |
| 188 | 50 | 23 |
| 187–186 | 50 | 0 at either floor |
| 185 | 47 | 26 |
| 184 | 47 | 0 |
| 183 | 29 | 1,899 |
| 182 | 29 | 0 |
| 181 | 27 | 72 |
| 180 | 26 | 272 |

For example, records 16 and 57 first connect at floor 180. Their saved chain has 228 moves and attains the floor. Their separation at floor 181 proves that every route between them reaches length 180 or lower. The component computation generates all trim edges and all admissible pivots on the saved words. Extensions appear by reversing trims. It processes word lengths in descending order and takes the union of components after adding each level. [Component enumeration](Components.cs) · [Forest and chain verification](components.py) · [Floor-180 forest](components-bank-floor180-incremental.forest.gz)

## The eight-dimensional comparison and fixed arms

- **Which 96-edge snakes are close to Carlson's 98?** Three of the eleven references are its three contiguous 96-edge subpaths. A fourth follows from the middle subpath by one arm exchange. For the other seven, the greatest attainable floor is bounded between 57 and 85 for donor 30, between 57 and 86 for donors 49, 59, 69 and 73, and between 51 and 83 for donors 99 and 114. The lower bounds have explicit sequences of endpoint moves. The note gives an exact formula in every dimension for the best floor when transferring between two fixed rooted arms. [Comparison, certificates and transfer theorem](eight.md)
- **Which full eight-dimensional arms fit together?** Joining Carlson's entire 98-edge snake to one of the eleven entire 96-edge reference snakes at a common endpoint requires dimension 13 in 15 of the 44 rooted pairings and dimension 14 in the other 29. At every pivot of a nine-dimensional snake of 185 edges or more, at least one side uses all nine directions. [Shared-coordinate proof, constructions and obstructions](pivot.md) · [All 44 placements](pivot.json)
- **Which arms can a longer nine-dimensional snake retain?** A terminal Carlson 98-edge copy gives a ceiling of 188 edges. For each of the five reference arms 30, 49, 59, 69 and 73 the greatest attainable length with that 96-edge arm terminal is exactly 191. An internal Carlson copy remains possible subject to a two-path problem in the opposite facet. [Terminal bounds and internal reduction](pivot.md)

## Reproducing the results

Run one guarded calculation at a time from the repository root. In PowerShell, define the following paths, then run the required group of commands.

```powershell
$round = (Resolve-Path 'milestones/320-arm-escape-depth').Path
$guard = (Resolve-Path 'milestones/256-two-exchange-parents/run.py').Path
```

These commands reproduce the four complete nine-dimensional closures. The first floor-181 pass is capped at 480,000 states. The next pass resumes its last partly expanded state and finishes the closure.

```powershell
python -B $guard "$round/depth.py" bank 183 140000
python -B $guard "$round/depth.py" bank 182 200000
python -B $guard "$round/lower.py" "$round/bank-floor182-limit200000.json" 480000
python -B $guard "$round/lower.py" "$round/bank-floor181-incremental.json" 900000
python -B $guard "$round/lower.py" "$round/bank-floor181-incremental-resume900000.json" 930000
```

To verify the two compact word sequences and reconstruct their record-component partition, run the following. The compact source and the full ledger generate the same partition. The full native run additionally records the SHA-256 digest of its uncompressed ledger. [Move replay](moves.py) · [Floor-181 digest](bank-floor181-incremental-resume900000.digest.json) · [Floor-180 digest](bank-floor180-incremental.digest.json)

```powershell
python -B $guard "$round/moves.py" verify bank-floor181-incremental-resume900000.moves.gz bank-floor180-incremental.moves.gz
python -B $guard "$round/components.py" "$round/bank-floor180-incremental.moves.gz"
```

The eight-dimensional runs use one Carlson seed. Recreate the partial floor-86 ledger from its compact certificate so that the donor-side searches can compare against it. The 470,000-state limit affects only the floor-86 Carlson traversal. Two disjoint permutation ranges cover all $8!$ relative axis permutations in the fixed-arm transfer calculation. The separate pivot calculation writes the 44 minimum dimensions and their witnesses.

```powershell
python -B $guard "$round/depth.py" eight 96 10000
python -B $guard "$round/moves.py" restore-ledger eight-floor86-incremental.moves.gz "$round/eight-floor86-incremental.txt.gz"
python -B $guard "$round/compare8.py" 96 86 470000
python -B $guard "$round/meet.py" 86 90000
python -B $guard "$round/meet.py" 85 110000
python -B $guard "$round/meet.py" 84 110000
python -B $guard "$round/handover.py" 4032 0
python -B $guard "$round/handover.py" 36288 4032
python -B $guard "$round/bridges.py"
python -B $guard "$round/pivot.py"
```
