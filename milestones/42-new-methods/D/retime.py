#!/usr/bin/env python3
"""Rerun the TIMEOUT instances of the non-bank sweeps with a longer limit.
usage: retime.py TL [WORKERS=4]   -> logs/retime_TL.txt (resumable)"""
import sys, os
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import nonbank_sweep as nb
TL = float(sys.argv[1]); NP = int(sys.argv[2]) if len(sys.argv) > 2 else 4
sets = {"v1": nb.sources(),
        "ext": [list(map(int, l.split())) for l in open(os.path.join(HERE, "inputs_ext.txt")) if l.strip()]}
logs = {"v1": "logs/nonbank_0_of_1.txt", "ext": "logs/nonbank_ext_0_of_1.txt"}
jobs = []
for name, lf in logs.items():
    for l in open(os.path.join(HERE, lf)):
        if "TIMEOUT" not in l: continue
        tag = l.split()[0]; i, ax, t = map(int, tag.split(":"))
        jobs.append((f"{name}/{tag}", sets[name][i], ax, t, TL))
res = os.path.join(HERE, f"logs/retime_{int(TL)}.txt")
done = {l.split()[0] for l in open(res)} if os.path.exists(res) else set()
todo = [j for j in jobs if j[0] not in done]
print(len(jobs), "timeouts,", len(todo), "to do", flush=True)
with Pool(NP) as p:
    for msg in p.imap_unordered(nb.job, todo):
        open(res, "a").write(msg + "\n")
        if "FOUND192" in msg:
            open(os.path.join(HERE, "FOUND192.txt"), "a").write(msg + "\n"); print(msg, flush=True)
