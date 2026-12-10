#!/usr/bin/env python3
"""Rerun listed ext instances (tags i:ax:t from TAGFILE, in file order) with a longer limit.
usage: retime_list.py TAGFILE TL WORKERS OUTLOG   (resumable; FOUND192 lines also go to FOUND192.txt)"""
import sys, os
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import nonbank_sweep as nb
TAGFILE, TL, NP, OUT = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
ext = [list(map(int, l.split())) for l in open(os.path.join(HERE, "inputs_ext.txt")) if l.strip()]
jobs = []
for tag in open(TAGFILE).read().split():
    i, ax, t = map(int, tag.split(":"))
    jobs.append((f"ext/{tag}", ext[i], ax, t, TL))
res = os.path.join(HERE, OUT)
done = {l.split()[0] for l in open(res)} if os.path.exists(res) else set()
todo = [j for j in jobs if j[0] not in done]
print(len(jobs), "tags,", len(todo), "to do", flush=True)
with Pool(NP) as p:
    for msg in p.imap_unordered(nb.job, todo, chunksize=1):
        open(res, "a").write(msg + "\n")
        if "FOUND192" in msg:
            open(os.path.join(HERE, "FOUND192.txt"), "a").write(msg + "\n"); print(msg, flush=True)
