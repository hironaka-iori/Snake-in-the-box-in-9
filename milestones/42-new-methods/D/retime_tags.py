#!/usr/bin/env python3
"""Rerun listed ext instances (tags i:ax:t from TAGFILE) with a longer limit.
usage: retime_tags.py TAGFILE TL [WORKERS=nproc] [OUT]   -> OUT (default logs/retime_tags_TL.txt, resumable)"""
import sys, os
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import nonbank_sweep as nb
TAGFILE = sys.argv[1]; TL = float(sys.argv[2]); NP = int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
ext = [list(map(int, l.split())) for l in open(os.path.join(HERE, "inputs_ext.txt")) if l.strip()]
jobs = []
for tag in open(TAGFILE).read().split():
    i, ax, t = map(int, tag.split(":"))
    jobs.append((f"ext/{tag}", ext[i], ax, t, TL))
res = sys.argv[4] if len(sys.argv) > 4 else os.path.join(HERE, f"logs/retime_tags_{int(TL)}.txt")
done = {l.split()[0] for l in open(res)} if os.path.exists(res) else set()
todo = [j for j in jobs if j[0] not in done]
print(len(jobs), "timeouts,", len(todo), "to do", flush=True)
with Pool(NP) as p:
    for msg in p.imap_unordered(nb.job, todo):
        open(res, "a").write(msg + "\n")
        if "FOUND192" in msg:
            open(os.path.join(HERE, "FOUND192.txt"), "a").write(msg + "\n"); print(msg, flush=True)
