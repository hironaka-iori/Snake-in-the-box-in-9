#!/usr/bin/env python3
"""Resumable sweep: for every bank snake / axis / side, ask halfsat for a 192 with that
half kept.  Priority by crossing count k on that axis.  usage: sweep.py WORKERS TL [klist]"""
import sys, json, os, subprocess, time
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
bank = json.load(open(os.path.join(HERE, "../../../work/bank9.json")))
W = int(sys.argv[1]); TL = int(sys.argv[2])
order = [int(t) for t in (sys.argv[3] if len(sys.argv) > 3 else "3,5,7,6,9,2,4,8,10").split(",")]
OUT = os.path.join(HERE, "sweep_results.txt")
done = set()
if os.path.exists(OUT):
    for line in open(OUT):
        if line.startswith("idx="):
            f = dict(t.split("=") for t in line.split() if "=" in t)
            done.add((int(f["idx"]), int(f["axis"]), int(f["side"])))
tasks = []
for k in order:
    for i, e in enumerate(bank):
        s = e["vertex_sequence"]
        for a in range(9):
            if sum(1 for j in range(len(s) - 1) if s[j] ^ s[j + 1] == 1 << a) != k: continue
            for side in (0, 1):
                if (i, a, side) not in done: tasks.append((i, a, side, k))
print(len(tasks), "tasks", flush=True)
def run(t):
    i, a, side, k = t
    t0 = time.time()
    try:
        r = subprocess.run(["timeout", str(TL), "python3", os.path.join(HERE, "halfsat.py"), str(i), str(a), str(side),
                            "--extra", "1", "--tl", str(TL)], capture_output=True, text=True)
        out = r.stdout.strip()
    except Exception as ex:
        out = ""
    if not out.startswith("idx="):
        out = f"idx={i} axis={a} side={side} k={k} TIMEOUT t={time.time()-t0:.0f}"
    with open(OUT, "a") as f: f.write(out.replace("\n", " | ") + "\n")
    if "FOUND192" in out: print(out, flush=True)
with ThreadPoolExecutor(W) as ex: list(ex.map(run, tasks))
