#!/usr/bin/env python3
"""Facet-fixed exact repair: for bank 191 snake k, axis ax, side t, fix the snake's vertex set
on the facet {x_ax = t} (chosen AND unchosen vertices), free the other facet completely, and
decide exactly whether a snake of >= L edges exists.  Crossing positions and crossing count
are free.  usage: face_sat.py L TIMEOUT WORKER NWORKERS   (resumable via logs/face_L.txt)
"""
import sys, os, json, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from qsat import solve, check

if __name__ == "__main__":
    L = int(sys.argv[1]); tl = float(sys.argv[2]); w = int(sys.argv[3]); nw = int(sys.argv[4])
    bank = json.load(open(os.path.join(HERE, "../../../work/bank9.json")))
    jobs = [(k, ax, t) for k in range(len(bank)) for ax in range(9) for t in (0, 1)]
    res = os.path.join(HERE, f"logs/face_{L}.txt")
    done = set()
    if os.path.exists(res):
        done = {l.split()[0] for l in open(res) if l.strip()}
    for j, (k, ax, t) in enumerate(jobs):
        if j % nw != w: continue
        tag = f"{k}:{ax}:{t}"
        if tag in done: continue
        S = set(bank[k]["vertex_sequence"])
        fixed = {u: (u in S) for u in range(512) if (u >> ax) & 1 == t}
        nf = sum(fixed.values())
        t0 = time.time()
        st, p, it, cuts = solve(9, L, fixed, tl)
        msg = f"{tag} fixedverts={nf} free={192-nf} {st} iters={it} cuts={cuts} {time.time()-t0:.0f}s"
        if p:
            err = check(9, p)
            msg += f" edges={len(p)-1} check={'OK' if err is None else err} : " + " ".join(map(str, p))
        print(msg, flush=True)
        with open(res, "a") as f: f.write(msg + "\n")
