#!/usr/bin/env python3
"""Exact shadow-neighbourhood search.  For bank snake k and axis ax, the shadow is the set of
Q8 points (projection along ax) that the snake visits.  Decide exactly whether a snake with
>= L edges exists whose shadow differs from the bank shadow in at most r points
(symmetric difference).  Lift order, crossing count and crossing positions are all free.
usage: shadow_sat.py L R TIMEOUT WORKER NWORKERS [k-range a:b]  (resumable via logs/shadow_L_R.txt)
optional env: TAGS="k:ax,k:ax,..." runs exactly these tags in this order (shard filter still applies;
use WORKER=0 NWORKERS=1 to run all); SHADOW_LOG=name.txt logs to logs/name.txt instead.
"""
import sys, os, json, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from qsat import solve, check
from pysat.card import CardEnc, EncType

def proj(v, ax): return (v & ((1 << ax) - 1)) | ((v >> (ax + 1)) << ax)
def up(p, ax, t): return (p & ((1 << ax) - 1)) | (t << ax) | ((p >> ax) << (ax + 1))

def extra_for(sh, ax, r):
    def extra(pool, s):
        cls = []; diff = []
        for p in range(256):
            a, b = s[up(p, ax, 0)], s[up(p, ax, 1)]
            z = pool.id(("z", p))
            cls += [[-a, z], [-b, z], [-z, a, b]]
            diff.append(-z if p in sh else z)
        if r == 0:
            cls += [[-d] for d in diff]
        else:
            cls += CardEnc.atmost(lits=diff, bound=r, vpool=pool, encoding=EncType.totalizer).clauses
        return cls
    return extra

def run_one(bank, k, ax, L, r, tl):
    S = bank[k]["vertex_sequence"]; sh = set(proj(u, ax) for u in S)
    return solve(9, L, {}, tl, extra=extra_for(sh, ax, r)), len(sh)

if __name__ == "__main__":
    L = int(sys.argv[1]); r = int(sys.argv[2]); tl = float(sys.argv[3]); w = int(sys.argv[4]); nw = int(sys.argv[5])
    lo, hi = (map(int, sys.argv[6].split(":")) if len(sys.argv) > 6 else (0, 131))
    bank = json.load(open(os.path.join(HERE, "../../../work/bank9.json")))
    jobs = [(k, ax) for k in range(lo, hi) for ax in range(9)]
    if os.environ.get("TAGS"):
        jobs = [tuple(map(int, t.split(":"))) for t in os.environ["TAGS"].split(",") if t.strip()]
    res = os.path.join(HERE, "logs", os.environ.get("SHADOW_LOG") or f"shadow_{L}_{r}.txt")
    done = set()
    if os.path.exists(res):
        done = {l.split()[0] for l in open(res) if l.strip()}
    for j, (k, ax) in enumerate(jobs):
        if (k * 9 + ax) % nw != w: continue  # global job index, so a k-range run keeps the full-range shard assignment
        tag = f"{k}:{ax}"
        if tag in done: continue
        t0 = time.time()
        (st, p, it, cuts), nsh = run_one(bank, k, ax, L, r, tl)
        msg = f"{tag} shadow={nsh} r={r} {st} iters={it} cuts={cuts} {time.time()-t0:.0f}s"
        if p:
            err = check(9, p)
            msg += f" edges={len(p)-1} check={'OK' if err is None else err} : " + " ".join(map(str, p))
        print(msg, flush=True)
        with open(res, "a") as f: f.write(msg + "\n")
