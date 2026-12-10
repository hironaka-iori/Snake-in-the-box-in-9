#!/usr/bin/env python3
"""Collect SNAKE/BEST lines from Q9 NRPA logs, verify with src/check.py logic,
canonicalise with src/canon.py and compare 191-edge classes with work/bank9.json.
Writes new191.txt (vertex lists of 191s not in the bank) and found192.txt."""
import sys, glob, json, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "../../40-lower-bound-search/src"))
from check import check
from canon import canon
bank = json.load(open(os.path.join(here, "../../../work/bank9.json")))
bankc = {canon(e["vertex_sequence"]) for e in bank}
files = sys.argv[1:] or glob.glob(os.path.join(here, "logs/q9*.log"))
cls = {}; hist = {}
for f in files:
    for line in open(f):
        if not (line.startswith("SNAKE") or line.startswith("BEST")): continue
        seq = [int(t) for t in line.split(":", 1)[1].split()]
        e = len(seq) - 1
        if e < 189: continue
        err = check(9, seq)
        if err: print("INVALID", f, err); continue
        c = canon(seq)
        if c not in cls: cls[c] = seq; hist[e] = hist.get(e, 0) + 1
print("distinct classes by edges:", dict(sorted(hist.items(), reverse=True)))
c191 = [c for c in cls if len(c) == 191]
new = [c for c in c191 if c not in bankc]
print(f"191 classes: {len(c191)}, in bank: {len(c191)-len(new)}, NEW: {len(new)}")
with open(os.path.join(here, "new191.txt"), "w") as o:
    for c in new: o.write(" ".join(map(str, cls[c])) + "\n")
big = [c for c in cls if len(c) >= 192]
if big:
    with open(os.path.join(here, "found192.txt"), "a") as o:
        for c in big: o.write(" ".join(map(str, cls[c])) + "\n")
    print("FOUND >=192:", len(big))
