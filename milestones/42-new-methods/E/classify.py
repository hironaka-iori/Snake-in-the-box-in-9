#!/usr/bin/env python3
"""Validate BEST lines (check.py logic) and count canonical classes vs work/bank9.json.
Usage: classify.py N MINEDGES files...   Writes new (non-bank) classes >= MINEDGES to new_classes_N.txt"""
import sys, json, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '../../40-lower-bound-search/src'))
from canon import canon
from check import check
n = int(sys.argv[1]); mn = int(sys.argv[2])
bank = json.load(open(os.path.join(here, '../../../work/bank9.json')))
bankc = {canon(e['vertex_sequence']) for e in bank}
cl = {}; bad = 0
for f in sys.argv[3:]:
    for l in open(f):
        if not l.startswith('BEST'): continue
        s = [int(t) for t in l.split(':', 1)[1].split()]
        if len(s) - 1 < mn: continue
        if check(n, s) is not None: bad += 1; continue
        cl.setdefault(canon(s), s)
by = {}
for c in cl: by.setdefault(len(c), []).append(c)
for L in sorted(by, reverse=True):
    nb = sum(c in bankc for c in by[L])
    print(f"edges={L}: {len(by[L])} classes, in bank {nb}, new {len(by[L]) - nb}")
print("invalid", bad)
with open(os.path.join(here, f'new_classes_{n}.txt'), 'w') as o:
    for c, s in sorted(cl.items(), key=lambda kv: -len(kv[0])):
        if c not in bankc: o.write(f"BEST {len(s)-1} new : " + ' '.join(map(str, s)) + '\n')
