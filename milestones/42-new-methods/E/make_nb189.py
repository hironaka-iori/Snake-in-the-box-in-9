#!/usr/bin/env python3
"""Build new189_canon.txt: verified 189-edge classes from logs/*.txt and logs/prod/*.txt that are not a
sub-path of a bank 191 (up to 2 end edges removed) or of any >=190 snake found here (1 or 2 end edges removed).
Writes each class in both directions, canonicalised to start at 0 with coordinates in order of first use."""
import sys, os, json, glob
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '../../40-lower-bound-search/src'))
from canon import canon
from check import check
long_, c189 = [], {}
for e in json.load(open(os.path.join(here, '../../../work/bank9.json'))): long_.append(e['vertex_sequence'])
for f in glob.glob(os.path.join(here, 'logs/*.txt')) + glob.glob(os.path.join(here, 'logs/prod/*.txt')):
    for l in open(f):
        if not l.startswith('BEST'): continue
        s = [int(t) for t in l.split(':', 1)[1].split()]
        if len(s) - 1 < 189 or check(9, s) is not None: continue
        if len(s) - 1 >= 190: long_.append(s)
        else: c189.setdefault(canon(s), s)
sub = set()
for s in long_:
    L = len(s) - 1
    for a in range(3):
        for b in range(3):
            if L - a - b == 189: sub.add(canon(s[a:len(s) - b]))
def canonv(q):
    lab = {}; v = 0; vs = [0]
    for i in range(len(q) - 1):
        t = (q[i] ^ q[i + 1]).bit_length() - 1
        if t not in lab: lab[t] = len(lab)
        v ^= 1 << lab[t]; vs.append(v)
    return vs
keep = [s for c, s in c189.items() if c not in sub]
with open(os.path.join(here, 'new189_canon.txt'), 'w') as f:
    for s in keep:
        for q in (s, s[::-1]): f.write(' '.join(map(str, canonv(q))) + '\n')
print(f"189 classes: {len(c189)}, not sub-paths of known >=190: {len(keep)}")
