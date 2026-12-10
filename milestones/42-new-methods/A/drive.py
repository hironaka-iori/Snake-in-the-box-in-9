#!/usr/bin/env python3
"""Sweep screw cases. Usage: drive.py n N mlo_copies_max timeout log [Kmin] [workers]
For every case with order K>=Kmin and m with K*m>=N+2 and m<=(N+1)/copiesmin, solve. Resumable."""
import sys, os, json
from multiprocessing import Pool
from cases import cases
from screwsat import solve
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../40-lower-bound-search/src"))
from check import check
n, N, cmin, to, log = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
Kmin = int(sys.argv[6]) if len(sys.argv) > 6 else 3
W = int(sys.argv[7]) if len(sys.argv) > 7 else 4
done = set()
if os.path.exists(log):
    for line in open(log):
        try: done.add(json.loads(line)["key"])
        except Exception: pass
tasks = []
for K, perm, mask, part, pats in cases(n):
    if K < Kmin: continue
    def gg(x):
        y = 0
        for i in range(n):
            if x >> i & 1: y |= 1 << perm[i]
        return y ^ mask
    o = 1; x = gg(0)
    while x != 0: x = gg(x); o += 1
    if o < 2: continue
    mlo = -(-(N + 2) // o)
    mhi = int((N + 1) / cmin)
    for m in range(max(mlo, 2, int(os.environ.get('MMIN', 2))), mhi + 1):
        key = f"{n}:{N}:{','.join(map(str,perm))}:{mask}:{m}"
        if key in done: continue
        tasks.append((m, K, perm, mask, key))
tasks.sort()
print(len(tasks), "tasks", flush=True)
def run(t):
    m, K, perm, mask, key = t
    st, seq = solve(n, N, perm, mask, m, to)
    ok = None
    if seq: ok = check(n, seq) or "OK"
    return dict(key=key, K=K, m=m, st=st, ok=ok, seq=seq)
with Pool(W) as p, open(log, "a") as f:
    for r in p.imap_unordered(run, tasks):
        f.write(json.dumps(r) + "\n"); f.flush()
        if r["st"] == "SAT": print("SAT", r["key"], r["ok"], flush=True)
