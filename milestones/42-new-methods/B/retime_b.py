#!/usr/bin/env python3
"""Rerun listed D ext instances (tags i:ax:t) at a longer limit; same as D/retime_tags.py
but writes to D/logs/retime_b_TL.txt (resumable). FOUND192 lines also go to D/FOUND192.txt.
usage: [RB_SUFFIX=b] retime_b.py TAGFILE TL [WORKERS]  (suffix appended to log name)"""
import sys, os
from multiprocessing import Pool
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "D")
sys.path.insert(0, D)
import nonbank_sweep as nb
TAGFILE = sys.argv[1]; TL = float(sys.argv[2]); NP = int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
ext = [list(map(int, l.split())) for l in open(os.path.join(D, "inputs_ext.txt")) if l.strip()]
jobs = []
for tag in open(TAGFILE).read().split():
    i, ax, t = map(int, tag.split(":"))
    jobs.append((f"ext/{tag}", ext[i], ax, t, TL))
res = os.path.join(D, f"logs/retime_b_{int(TL)}{os.environ.get('RB_SUFFIX', '')}.txt")
done = {l.split()[0] for l in open(res)} if os.path.exists(res) else set()
todo = [j for j in jobs if j[0] not in done]
print(len(jobs), "tags,", len(todo), "to do", flush=True)
with Pool(NP) as p:
    for msg in p.imap_unordered(nb.job, todo):
        open(res, "a").write(msg + "\n")
        if "FOUND192" in msg:
            open(os.path.join(D, "FOUND192.txt"), "a").write(msg + "\n"); print(msg, flush=True)
