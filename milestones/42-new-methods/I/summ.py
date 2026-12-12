#!/usr/bin/env python3
"""Summarise cube logs: per class, counts of SAT/UNSAT/UNKNOWN and total cubes."""
import glob, json, collections, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
for f in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'logs/main_*.jsonl'))):
    c = collections.Counter(); t = 0.0; seen = set()
    for l in open(f):
        r = json.loads(l)
        if tuple(r['prefix']) in seen: continue
        seen.add(tuple(r['prefix'])); c[r['status']] += 1; t += r['time']
    print(os.path.basename(f), dict(c), f'cpu_s={t:.0f}')
