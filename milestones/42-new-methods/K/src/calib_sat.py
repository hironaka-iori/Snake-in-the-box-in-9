#!/usr/bin/env python3
"""Calibration of the whole-axis SAT release.
(1) identity: releasing all O-runs of (e,s) with target = current length must be SAT (Q9 bank snake).
(2) damage: in Q7/Q8 optimum, replace k O-runs of (e,s) by random shorter O-facet paths; releasing all
    O-runs of (e,s) must recover a(n) and prove a(n)+1 impossible (a(7)=50, a(8)=98)."""
import sys, os, json, random, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'selftest.py')).read())
import jrepair
def allwin(S, e, s): return [(i - 1, j + 1) for (i, j) in oruns(S, e, s)]
mode = sys.argv[1]
if mode == 'identity':
    bank = [d['vertex_sequence'] for d in json.load(open(sys.argv[2]))]
    for sid in map(int, sys.argv[3].split(',')):
        S = bank[sid]
        for e in range(9):
            for s in (0, 1):
                t = time.time(); st, p = jrepair.repair(9, S, allwin(S, e, s), len(S) - 1, time_budget=300)
                print(sid, e, s, st, p is not None and is_snake(9, p) and len(p) == len(S), f"{time.time()-t:.1f}", flush=True)
else:
    n = int(sys.argv[2]); k = int(sys.argv[3]); trials = int(sys.argv[4]); rng = random.Random(int(sys.argv[5]))
    S0 = Q7 if n == 7 else Q8; opt = len(S0) - 1; ok = bad = skip = 0
    for t in range(trials):
        e = rng.randrange(n); s = rng.randrange(2); R = oruns(S0, e, s)
        inner = [q for q in range(len(R)) if R[q][0] > 0 and R[q][1] < len(S0) - 1]
        if len(inner) < k: skip += 1; continue
        D = damage(n, S0, e, s, sorted(rng.sample(inner, k)), rng)
        if D is None or len(D) - 1 >= opt: skip += 1; continue
        t0 = time.time()
        st1, p1 = jrepair.repair(n, D, allwin(D, e, s), opt, time_budget=300)
        st2, p2 = jrepair.repair(n, D, allwin(D, e, s), opt + 1, time_budget=300)
        g = st1 == 'SAT' and is_snake(n, p1) and len(p1) - 1 >= opt and st2 == 'UNSAT'
        ok += g; bad += (not g)
        print(f"e={e} s={s} runs={len(R)} damaged={len(D)-1} opt:{st1} opt+1:{st2} {'OK' if g else 'FAIL'} {time.time()-t0:.1f}s", flush=True)
    print(f"n={n} k={k} ok={ok} bad={bad} skip={skip}")
