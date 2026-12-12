#!/usr/bin/env python3
"""Calibration: damage optimal Q7/Q8 snakes on k returns of one axis, check K recovers a(n)."""
import sys, random, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'selftest.py')).read())
n = int(sys.argv[1]); k = int(sys.argv[2]); trials = int(sys.argv[3]); seed = int(sys.argv[4])
S0 = Q7 if n == 7 else Q8
opt = len(S0) - 1
rng = random.Random(seed)
ok = bad = skip = 0
for t in range(trials):
    e = rng.randrange(n); s = rng.randrange(2)
    R = oruns(S0, e, s)
    inner = [q for q in range(len(R)) if R[q][0] > 0 and R[q][1] < len(S0) - 1]
    if len(inner) < k: skip += 1; continue
    idxs = sorted(rng.sample(inner, k))
    D = damage(n, S0, e, s, idxs, rng)
    if D is None or len(D) - 1 >= opt: skip += 1; continue
    RD = oruns(D, e, s)
    # the damaged runs keep their O-run index (O-facet replacement keeps run structure)
    ranges = [RD[q] for q in idxs]
    t0 = time.time()
    r = solve(n, D, ranges, opt, timeout=60)
    r2 = solve(n, D, ranges, opt + 1, timeout=60)
    good = r['result'] == 'SAT' and r.get('valid') and r2['result'] in ('UNSAT', 'PRUNED')
    if good: ok += 1
    else:
        bad += 1; print("FAIL", e, s, idxs, len(D)-1, r["result"], r.get("valid"), r2["result"]); print(r["raw"]); print(r2["raw"])
    print(f"trial {t} e={e} s={s} R={idxs} damaged={len(D)-1} -> {r.get('total')} (T={r['T']}) found={r['result']} opt+1:{r2['result']} ceil={r.get('ceil')} {time.time()-t0:.2f}s", flush=True)
print(f"n={n} k={k} ok={ok} bad={bad} skip={skip}")
