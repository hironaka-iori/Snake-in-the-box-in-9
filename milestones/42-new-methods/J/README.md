# J: multi-window SAT repair and crossover (Q9, target >= 192 edges)

Worker J (Dec 2026). Status: in progress.

## Encoding (`repair.py`)
The snake's vertices outside the freed windows stay fixed. One Boolean y[v] per *candidate*
vertex: not fixed, and adjacent to no fixed vertex other than the fixed window ends. Constraints:
every used free vertex has exactly two used neighbours (fixed window ends count); every fixed window
end has exactly one used free neighbour; where a snake end is freed (head/tail window), exactly one
used free vertex is an endpoint (degree 1); at least 193 - |fixed| free vertices are used.
Degrees are counted in the induced graph, so a model is an induced path plus possibly induced
cycles (including "crossed" pairings of two interior windows, which close the middle fixed part
into a cycle). Cycle components are removed lazily by the clause "not all free vertices of this
cycle" (sound: these vertices induce the same cycle in any model that uses all of them). A path
component can never be blocked; with two terminals in total, a model with several components has
exactly one path, so the loop terminates.
Window lengths are not fixed, so all lengths are covered at once, and freeing a larger window is
a relaxation of every smaller window inside it: an UNSAT pair of 40-edge windows excludes every
pair of sub-windows. Solver: Glucose 4 via python-sat (supports time limits; CaDiCaL 1.5.3 in
python-sat is similar in speed but cannot be interrupted). The command-line cadical/kissat were not
available in this container. A bipartite balance constraint was tried and slowed the solver; it is off.

Parity: Q9 is bipartite, so two interior windows can only change the length by an even amount
(target 193); a window at a snake end makes odd changes possible. Target 192 covers both.

## Calibration
- Sanity: freeing any window pair and asking for the original length re-finds a snake (checked
  with `is_snake`) on random Q8 and Q9 instances.
- Q7 (`calib.py 7 18 400 3`): hill-climb by random two-window repairs (L <= 18, target current+1)
  from a random greedy 25-edge snake reaches **50 edges = a(7)** (`results/calib_q7_50.txt`,
  check.py OK). Seeds 2 and 4 stop at 48 (local optimum for this move).
- Q8 (`calib.py 8 20 3000 1`): from a greedy 45-edge snake to 85 edges.
- Cost in Q9: two interior 40-edge windows take about 0.05 s; with a free snake end about 1-10 s;
  beyond 48 edges per window the cost is very uneven (0.01 s to > 400 s at 52-60).

## (a) Two-window sweep (`sweep2.py L TIMEOUT`, driver `run_sweep.sh`)
All pairs of disjoint 40-edge windows (a, a+40), a = -1 .. N-41 (a = -1 frees the head,
a + 40 = N the tail), on every bank snake. Log `logs/L40/s{id}.txt` (`a1 a2 STATUS secs`),
re-running skips logged pairs. Results: see below.

## Results
(in progress)
