#!/usr/bin/env python3
"""Rerun the TIMEOUT instances of the ext non-bank sweep shards with a longer limit.
usage: retime_ext.py TL [WORKERS=nproc]   -> logs/retime_ext_TL.txt (resumable)"""
import sys, os, glob
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import nonbank_sweep as nb
TL = float(sys.argv[1]); NP = int(sys.argv[2]) if len(sys.argv) > 2 else os.cpu_count()
ext = [list(map(int, l.split())) for l in open(os.path.join(HERE, "inputs_ext.txt")) if l.strip()]
jobs = []
for lf in sorted(glob.glob(os.path.join(HERE, "logs/nonbank_ext_*_of_40.txt"))):
    if int(os.path.basename(lf).split("_")[2]) in (37, 38, 39): continue  # B handles shards 37-39
    for l in open(lf):
        if "TIMEOUT" not in l: continue
        tag = l.split()[0]; i, ax, t = map(int, tag.split(":"))
        jobs.append((f"ext/{tag}", ext[i], ax, t, TL))
skipf = os.path.join(HERE, "m8_timeouts.txt")  # tags covered by S1 (M8 shards 16-23)
skip = {"ext/" + l.strip() for l in open(skipf)} if os.path.exists(skipf) else set()
res = os.path.join(HERE, f"logs/retime_ext_{int(TL)}.txt")
done = {l.split()[0] for l in open(res)} if os.path.exists(res) else set()
todo = [j for j in jobs if j[0] not in done and j[0] not in skip]
print(len(jobs), "timeouts,", len(todo), "to do", flush=True)
with Pool(NP) as p:
    for msg in p.imap_unordered(nb.job, todo):
        open(res, "a").write(msg + "\n")
        if "FOUND192" in msg:
            open(os.path.join(HERE, "FOUND192.txt"), "a").write(msg + "\n"); print(msg, flush=True)
