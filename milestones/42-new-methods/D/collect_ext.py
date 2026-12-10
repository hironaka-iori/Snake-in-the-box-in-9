#!/usr/bin/env python3
"""Collect non-bank 188-190 snakes from committed logs into inputs_ext.txt (one vertex list
per line, one per canonical class, sorted).  Excludes classes that are sub-paths of a bank
191 and classes already in the first non-bank run (nonbank_sweep.sources())."""
import sys, glob, os, json
HERE = os.path.dirname(os.path.abspath(__file__))
M = os.path.join(HERE, "../..")
sys.path.insert(0, os.path.join(M, "40-lower-bound-search/src"))
from canon import canon
from check import check
import nonbank_sweep
bank = json.load(open(os.path.join(M, "../work/bank9.json")))
sub = set()
for e in bank:
    s = e["vertex_sequence"]
    for L in (188, 189, 190):
        for i in range(192 - L):
            sub.add(canon(s[i:i + L + 1]))
first = {canon(s) for s in nonbank_sweep.sources()}
files = sorted(f for f in glob.glob(os.path.join(M, "40-lower-bound-search/logs/**/*"), recursive=True)
               + glob.glob(os.path.join(M, "42-new-methods/**/*.txt"), recursive=True)
               + glob.glob(os.path.join(M, "42-new-methods/**/*.log"), recursive=True)
               if os.path.isfile(f) and "inputs_ext" not in f and "/D/logs/" not in f)
cls = {}
for f in files:
    for line in open(f, errors="ignore"):
        if ":" in line and ("BEST" in line or "new19" in line): t = line.split(":", 1)[1]
        elif line[:1].isdigit() and "=" not in line and ":" not in line: t = line
        else: continue
        try: s = [int(x) for x in t.split()]
        except ValueError: continue
        if not 189 <= len(s) <= 191 or check(9, s) is not None: continue
        c = canon(s)
        if c in sub or c in first or c in cls: continue
        cls[c] = s
out = sorted(cls.values(), key=lambda s: (-len(s), canon(s)))
open(os.path.join(HERE, "inputs_ext.txt"), "w").write("".join(" ".join(map(str, s)) + "\n" for s in out))
from collections import Counter
print(len(out), Counter(len(s) - 1 for s in out))
