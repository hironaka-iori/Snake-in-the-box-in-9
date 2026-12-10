#!/usr/bin/env python3
"""make_prefixes.py SET P -> prefixes/SET_P.txt
SET: bank (bank_canon.txt), nb190 (new190_canon.txt), nb189 (new189_canon.txt).
Each source line is a canonical snake (starts at 0, coordinates introduced in order).
Keeps the first P edges, deduplicates by (vertex set, head) in first-seen order (deterministic)."""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
SRC = {'bank': 'bank_canon.txt', 'nb190': 'new190_canon.txt', 'nb189': 'new189_canon.txt'}
S, P = sys.argv[1], int(sys.argv[2])
seen = set(); out = []
for l in open(os.path.join(here, SRC[S])):
    s = [int(t) for t in l.split()]
    if len(s) <= P: continue
    p = s[:P + 1]; key = (frozenset(p), p[-1])
    if key in seen: continue
    seen.add(key); out.append(p)
os.makedirs(os.path.join(here, 'prefixes'), exist_ok=True)
with open(os.path.join(here, 'prefixes', f'{S}_{P}.txt'), 'w') as f:
    for p in out: f.write(' '.join(map(str, p)) + '\n')
print(len(out))
