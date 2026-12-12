# G: exact fibre-chain search in the Q5 x Q4 product family

Status: work in progress. Tables are filled in as runs finish. **No 192 found.**

## Model
Coordinates (u, f): u in Q5 (heavy, 5 bits), f in Q4 (light, 4 bits). A snake in this family is a walk
over fibres H[0], H[1], ..., H[K-1] (consecutive fibres are Q4-adjacent, repeats allowed). Segment S_k is
an induced path of Q5 placed in fibre H[k], and the walk takes one light move from end(S_k) to start(S_{k+1})
at the same Q5 point. For i < j the induced-path conditions of the Q9 snake are exactly:

| relation of H[i], H[j] | condition |
|---|---|
| equal | S_j avoids the closed Q5-neighbourhood of S_i |
| Q4-adjacent, j = i+1 | end(S_i) = start(S_j) and S_i ∩ S_j = {that point} |
| Q4-adjacent, j > i+1 | S_i ∩ S_j = ∅ |
| distance >= 2 | none |

(Q9 vertices (x,f), (y,g) are adjacent iff f=g and x~y, or x=y and f~g.) Vertices = Σ|S_k|, and edges = vertices - 1.
`bankadmit.py` checks that all 127 Q5xQ4 bank snakes satisfy exactly these rules (0 rejected).

## Solver: `chainw.c` (fixed light word)
- All induced paths of Q5 are enumerated per start point as (uint32 mask, end, transitions). There are 41186 per start, 14 vertices max.
- DFS places S_0, S_1, ... in order. The forbidden mask of each later position is updated with AND/OR only.
- Symmetry: Aut(Q5) is broken by fixing start(S_0)=0 and requiring S_0's transitions in first-use order. Aut(Q4) and
  reversal are broken on the word side (canonical words / Hamiltonian-path representatives).
- Bound: a DP over partitions of the unplaced positions into consecutive windows. A window costs
  min(M(window), Σ per-position bound). M(window) is the exact maximum of that window solved alone
  (start free), and it depends only on the window's light word up to relabelling and reversal. It is computed recursively by the
  same search and cached in `blocks_h5.txt` (key = canonical word). The per-position bound is the longest induced path
  of Q5 inside the currently allowed set (`lip`, cached).
- `chain2.c` is the earlier single-segment version (Hamiltonian path input). `chainw.c` supersedes it.

## Soundness checks
1. **Bug found by the bank re-find test (fixed).** The first `lip()` removed each processed start vertex from the
   allowed set, which also dropped paths through that vertex as an interior point. This made the bound unsound.
   With the first 19 segments of bank #0 fixed, the search wrongly answered UNSAT. Fixed, and `LIPTEST=1 ./chainw 5 4 0 0`
   compares `lip` with a brute-force scan of all enumerated paths on 200 000 random forbidden sets: 0 mismatches.
   All results from before the fix were discarded (moved to `logs/invalid_lipbug/`, do not use).
   Two later engineering bugs did not affect soundness. Time limits were not checked inside candidate loops, and the `ubF`
   hash cache could fill up, after which its probe loop spun forever. Both are fixed. They only caused hangs, not wrong answers.
2. **Graduated bank re-find** (`bankgrad.sh IDX 192`): fix the first k segments of bank snake IDX (light word and
   segment masks from `bankseed.py`), and the search must find >= 192 vertices on that word. Results are in `logs/bankgrad_*.txt`.
3. **Calibration, single segment per fibre** (Hamiltonian fibre order). Every SAT output passes `src/check.py`:
   - Q5xQ2 (Q7): max 50 vertices = 49 edges (a(7) = 50). The older plain DFS `chain1.c` (no window bounds) gives the same.
   - Q5xQ3 (Q8): max 95 vertices = 94 edges on each of the 3 Hamiltonian paths of Q3 (a(8) = 98).
   So single-segment chains fall short of the known maxima, as the bank's hub fibres also suggest.

## Fibre capacity LF_r (`lfr.py`, CP-SAT; LF_2 rechecked by exhaustive pairs in `lf2.c`)
LF_r(Q5) = max vertices of an induced linear forest in Q5 with <= r paths: **14, 14, 15, 16, 16, 16** for r = 1..6.
So a single Q5 fibre never holds more than 16 snake vertices, and two segments in one fibre hold <= 14 together.
`chainw` uses this in two ways. Inside each window, positions in the same fibre share the cap LF_r. Globally,
placed + future vertices in fibre f are <= LF_{r_f}, where r_f = visits of the word to f. Window maxima computed with and
without this bound agree on all 21 shared windows.

## Results
Notation: L = light word length = total number of crossings of the 4 light axes; segments = L+1; target 193 vertices (192 edges).
The decomposition is fully general. Any Q9 snake and any choice of 4 "light" axes give such a word and segments.
So "no 193 vertices with L <= x" means: **no 192-edge snake has 4 axes that are crossed <= x times in total.**

### Exact window maxima W_k (max vertices over all k-segment chains, any light word, revisits allowed)
W1..W5 = 14, 26, 39, 52, 64. (Consecutive segments lose: two segments joined by one crossing hold <= 26, against 28 for two disjoint ones.)

### L <= 14: impossible
15 segments split into three 5-windows give <= 3 x 64 = 192 vertices < 193. Fewer segments give less.
`./chainw 5 4 193 -e L` with KMAX=5 leaves **0 words for every L = 1..14** (`logs/enum_L1-14_V193.txt`).
**No 192-edge snake in Q9 has some 4 axes crossed <= 14 times in total.**

**Audit / reproduction:** `./audit_L14.sh` recompiles `chainw.c` and rebuilds W2..W5 from an empty cache. It then
enumerates L = 1..14 and prints `words=0` for each. Checked on 11 Dec: W5=64 in 27 s. With `NOLF=1` (no LF_r cap), the
cache came out byte-identical after sorting.
How the claim follows: `enumw` prunes a prefix when DP(windows of the prefix) + min-partition of the remaining segments into
windows of size <= KMAX, each costing W_size, is < V. For L = 14 (15 segments) the root already gives 3 x W5 = 192 < 193.

### L = 15, single segment per fibre (Hamiltonian fibre order; `run_single.sh`, `logs/single_V193.txt`)
131 Hamiltonian paths of Q4 up to Aut(Q4) x reversal (`hampaths.py`, 91392 directed paths). Status: see log.

### Window precompute (`run_windows.sh`, KMAX=9)
All canonical light words of 6..9 segments (31, 107, 379, 1451 words) get an exact maximum, or a proven upper bound
when the exact solve exceeds WLIM CPU seconds. The window search refutes targets ub0, ub0-1, ... in turn. On time-out at
target t, t+1 has already been refuted, so `max <= t` is stored. Such windows are listed in `logs/windows_inexact.txt`. Windows are
only ever used as upper bounds, so this is sound.

### L = 15, all words (`run_enum.sh 15`, `logs/enum_L15_V193_*.txt`)
First pass, KMAX=9, 10 s CPU limit per word: 9 552 canonical words survive the prefix bound. Of these, 9 076 are UNSAT,
378 are TIMEOUT (second pass: `run_timeouts.sh 15`) and 98 are HAM (covered by `run_single.sh`), with 0 SAT.
W6..W9 (upper bounds) = 77, 90, 102, 114.
263 316 canonical words survive the 5-window bound. Each is decided exactly. Hamiltonian words are tagged HAM and left to the
single-segment sweep. Words over the per-word CPU limit are tagged TIMEOUT and re-run without a limit.

## Status at PAUSE (12 Dec, about 11:45 UTC): no 192, 0 SAT in every run
- L <= 14: impossible (proved; see audit above).
- L = 15, non-Hamiltonian: 9 552 words survive the KMAX=9 bound. 9 076 are UNSAT at 10 s and 378 hit TIMEOUT. In the 600 s second pass
  (`logs/timeouts_L15_lim600.txt`), 217/378 are done: 181 UNSAT, 36 TIMEOUT. 161 have not been run yet.
- L = 15, Hamiltonian (`logs/single_V193.txt`): 110/131 UNSAT, 21 TIMEOUT at 1800 s CPU.
- L = 16 (`logs/enum_L16_V193_s{0,1}of2.txt`, NOT finished): 250 669 UNSAT, 11 753 TIMEOUT (10 s), 0 SAT.
- Resume: `KMAX=9 NODELIM=10 ./run_enum.sh 16 193 2` skips logged words. `./run_timeouts.sh 15 600 2` skips done words.
  The Hamiltonian TIMEOUTs need long single runs (`KMAX=9 ./chainw 5 4 193 WORD`).
