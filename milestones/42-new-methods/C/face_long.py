#!/usr/bin/env python3
"""Rerun open facet-fixed 192 instances from ../B (face_sat.py model) with a longer limit.
usage: face_long.py TAG TIMEOUT   (TAG = k:ax:t); appends to logs/face_192_long.txt"""
import sys, os, json, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "../B"))
from qsat import solve, check
tag = sys.argv[1]; tl = float(sys.argv[2])
k, ax, t = map(int, tag.split(":"))
bank = json.load(open(os.path.join(HERE, "../../../work/bank9.json")))
S = set(bank[k]["vertex_sequence"])
fixed = {u: (u in S) for u in range(512) if (u >> ax) & 1 == t}
nf = sum(fixed.values()); t0 = time.time()
st, p, it, cuts = solve(9, 192, fixed, tl)
msg = f"{tag} fixedverts={nf} free={192-nf} {st} iters={it} cuts={cuts} {time.time()-t0:.0f}s limit={tl:.0f}"
if p:
    err = check(9, p)
    msg += f" edges={len(p)-1} check={'OK' if err is None else err} : " + " ".join(map(str, p))
print(msg, flush=True)
with open(os.path.join(HERE, "logs/face_192_long.txt"), "a") as f: f.write(msg + "\n")
