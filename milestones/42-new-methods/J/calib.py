#!/usr/bin/env python3
"""Calibration: hill-climb with two-window SAT repair in Q_n from a random greedy
snake (or a given snake). Each step frees a random window pair and asks for
current+1 edges. Usage: calib.py n L steps seed [file]"""
import sys, random, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from repair import repair, is_snake
n, Lmax, steps, seed = map(int, sys.argv[1:5])
rnd = random.Random(seed)
def greedy():
    seq = [0]; used = {0}; blocked = {0} | {1 << i for i in range(n)}
    while True:
        v = seq[-1]
        opts = [v ^ (1 << i) for i in range(n) if (v ^ (1 << i)) not in used and
                all(((v ^ (1 << i)) ^ (1 << j)) == v or ((v ^ (1 << i)) ^ (1 << j)) not in used for j in range(n))]
        if not opts: return seq
        u = rnd.choice(opts); seq.append(u); used.add(u)
if len(sys.argv) > 5:
    seq = [int(t) for t in open(sys.argv[5]).readline().split(':', 1)[1].split()]
else:
    seq = greedy()
assert is_snake(n, seq)
print('start', len(seq) - 1, flush=True)
t0 = time.time()
for it in range(steps):
    N = len(seq)
    L = min(Lmax, (N - 3) // 2)
    a = rnd.randrange(-1, N - L)
    a2s = [x for x in range(-1, N - L) if x >= a + L + 1 or x + L + 1 <= a]
    if not a2s: continue
    a2 = rnd.choice(a2s)
    w = sorted([(a, a + L), (a2, a2 + L)])
    st, p = repair(n, seq, w, len(seq), time_budget=30)
    if st == 'SAT':
        assert is_snake(n, p); seq = p
        print(f'it {it} t {time.time()-t0:.0f}s -> {len(seq)-1} via {w}', flush=True)
print('final', len(seq) - 1, 'BEST', len(seq) - 1, ':', ' '.join(map(str, seq)))
