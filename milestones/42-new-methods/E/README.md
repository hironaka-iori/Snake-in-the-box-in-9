# 42/E: diversity-penalised beam search with exact endgames

Status: no 192. Best verified length in Q9 is 191, and every 191 found is an archived class.
The exact endgames, however, settled several structured sub-questions (see "Exact results").

## Code
- `beam.c` (build: `gcc -O3 -march=native -fopenmp -o beam beam.c -lm`). A stochastic beam over growing
  snakes from 0,1,3,7, with new coordinates introduced in order (symmetry breaking) and states deduplicated by
  (vertex set, head). The child score is
  `a*free + b*reach - lam*pen + noise*N(0,1)`, where:
  - `free` is the number of vertices that are neither on the path nor adjacent to it;
  - `reach` is an upper bound on the further length, taken over the component of free vertices reachable from
    the head. It is the minimum of a bipartite parity bound and |C| - (dead - 1), where `dead` counts component
    vertices that can only be the last vertex of the path;
  - `pen` counts the K-transition windows of the prefix (coordinates relabelled by first use) that occur in the
    131 bank snakes, in either direction.

  `init=FILE P=p` seeds the beam with the first p edges of every line of FILE. At depth `E`, every beam state
  goes to an exact branch-and-bound DFS that uses the same `reach` bound. With node limit `NL` the answer is
  exact whenever the count `exact(within NL)` equals the number of states.
- `prod.sh`: a resumable driver that randomises P, K, lam, noise and b, with an endgame at depth 145 on all 20k
  states.
- `classify.py`: checks snakes (the logic of check.py) and compares canonical classes (canon.py) with
  `work/bank9.json`.
- `bank_canon.txt`: the 131 bank snakes in both directions, coordinate-canonicalised and starting at 0.
- `new190_canon.txt`: the non-bank 190 classes found here that are not a bank 191 minus an end edge, in both
  directions.

## Calibration on Q8 (target 98)
- Pure beam, free-count score: W=20k reaches 94, W=200k reaches 97, W=1M reaches 97.
- 16 stochastic seeds at W=30k (noise 1): 97 in 7 of 16 runs.
- With an exact endgame at depth 66, the top 6000 states solve exactly in about 1 s, with a best of 93-97.
- 15 distinct Q8 97 classes were found. No 98 was found, so the calibration did not reach its target.

## Q9 from scratch
The beam from an empty start plateaus far below the bank: W=20k gives 173-178, W=50k gives 178 and W=400k gives
179 (about 30 min).

## Q9 regrown from bank prefixes, with the diversity penalty
- With no penalty and P=120, W=10k: 191 reached; all 131 bank classes re-found, plus 353 classes of 190.
- With penalty K=16, lam >= 1: best 185. With K=24: 189. With K=32: 190. Every penalty that bites lowers the
  ceiling.
- Production (`prod.sh`, 9 completed runs with W=20k and E=145): P=60-90 gives 180-188, P=120 with lam=10 gives
  186, P=130 with lam=3 gives 189, and P=110 with K=40, lam=0.3 gives 191 (bank). Stronger divergence from the
  bank generally gives shorter snakes (not strictly monotone over these few runs).
- Endgame handoff depth (P=120, W=10k, K=32, lam=1). All 10k states are solved exactly at each depth:

  | E | DFS nodes | time (2 threads) | best |
  |---|---|---|---|
  | 176 | 6e4 | <1 s | 189 |
  | 165 | 6.7e5 | <1 s | 189 |
  | 155 | 9.4e6 | 4 s | 190 |
  | 145 | 1.6e8 | 46 s | 190 |
  | 135 | 1.7e9 | 627 s | 191 (17 classes, all bank) |

- In total, 131 distinct 191 classes were found, all in the bank (0 new). There were 363 classes of 190; 241 of
  them are a bank 191 minus an end edge.

## Exact results (DFS with node limit 1e12, so every count is a complete search)
- P=120: all 140 distinct 120-edge prefixes of bank snakes (both directions; vertex set plus head) have exact
  maximum completion 191. No 120-edge bank prefix extends to 192. This took 5.9e8 nodes.
- P=110: all 134 distinct 110-edge prefixes of bank snakes (both directions) have exact maximum completion
  191. This took 3.3e10 nodes and 23,806 s on 4 threads, sharing the cores with other runs. No 110-edge bank prefix extends to 192.
- The non-bank 190 classes form new basins. Of the 363 classes of 190 found, 122 are not a bank 191 minus an end
  edge. Their prefixes, in both directions, after dedup, give:

  | P | prefixes | nodes | exact max: 190 / 191 / 192 |
  |---|---|---|---|
  | 150 | 126 | 2.0e5 | 82 / 44 / 0 |
  | 140 | 122 | 3.4e6 | 78 / 44 / 0 |
  | 130 | 122 | 4.9e7 | 78 / 44 / 0 |
  | 120 | 122 | 4.3e8 | 77 / 45 / 0 |
  | 110 | 113 | 2.9e10 | 68 / 45 / 0 |

  Every 191 completion recorded (at most 20 per prefix) is an archived class.

## Conclusions
1. The from-scratch beam is far weaker than the bank (179 at W=400k). Its scoring heuristics do not reach the
   191 basin without help.
2. The bank-window diversity penalty works as intended: it pushes the search off the bank. Every setting that
   bites, however, costs 2-10 edges. The 131 bank classes share almost all their windows: there are only about
   1,100 distinct canonical 20-windows over all 131 snakes in both directions.
3. Exact endgames are cheap with the reach, parity and dead-end bound: about 3e4 nodes per prefix at depth 145,
   2e5 at 135 and 4e6 at 120. An exact suffix regrowth of 70 edges is therefore routine. A regrowth of 80 edges
   (P=110) is beyond a single 4-core machine in one hour.
4. Exact result: no 110-edge prefix of any bank snake, in either direction, extends to a 192-edge snake. No
   110-edge prefix of the 122 non-bank 190 classes extends to 192 either (113 distinct prefixes at P=110).

## Sharded exact regrowth (for the fleet)
- `regrow_shard.sh SET P W NW [JOBS=4]`: SET is bank, nb190 or nb189. The script runs exact DFS completion of
  each prefix in `prefixes/SET_P.txt` whose index i satisfies i % NW == W, with JOBS single-thread processes.
  - It appends `idx= max= nodes= secs=` per finished prefix to `logs/shard/SET_P_W_of_NW.log`, and skips
    indices already logged when re-run.
  - Any completion of 192 or more is verified with `src/check.py`, printed as `FOUND192 <vertices>` and appended
    to `logs/shard/FOUND192.txt`.
  - It builds `beam_shard` from `beam.c` if needed (gcc with OpenMP), and builds a missing prefix file with
    `make_prefixes.py`, which is deterministic.
- Prefix counts after dedup by (vertex set, head), at P=100/110/120: bank 123/134/140, nb190 110/113/122,
  nb189 105/111/121.
- `new189_canon.txt` comes from `make_nb189.py`. It holds 116 classes of 189, out of 202 found, that are not a
  sub-path of the bank or of any 190 or 191 found here, each in both directions.

## Split regrowth (restartable heavy prefixes)

`regrow_split.sh SET P IDX [K=6] [CAP=1e9] [JOBS=1]` runs the same exact suffix regrowth as
`regrow_shard.sh` for one prefix, but split into pieces: `split_prefix.py` extends the prefix by K edges
in every way the endgame DFS would branch (snake rule, lowest-unused-coordinate symmetry break, duplicate
vertex set + head + used-coordinate count dropped), and each piece runs the DFS with `B0=191`, which prunes
every branch that cannot reach 192 edges from the start. A piece that exceeds CAP nodes is split again.
Pieces are logged in `logs/split/SET_P_IDX/done.txt`, so a container restart costs at most the pieces in
flight. When all pieces are exact, `idx=IDX max=M ... split` goes to `logs/shard/SET_P_split.log`;
`max=191` there means "no completion of >= 192 edges" (with B0=191 a smaller true maximum also prints 191).
Check on bank P=100 idx 46: unsplit DFS 53.0M nodes (B0=0) / 32.03M nodes (B0=191); split K=4, CAP=2e6:
190 exact pieces, 32.03M nodes in total, max 191, matching the unsplit run.
