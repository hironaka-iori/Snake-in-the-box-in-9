#!/usr/bin/env python3
"""Decompose a bank Q6xQ3 snake into (light word, segments) in fchain coordinates.
Prints the word, the segment lengths, and the canonical form of the first maximal segment (REP)."""
import json, sys
b = json.load(open('../../../work/bank9.json'))
idx = int(sys.argv[1]); rev = len(sys.argv) > 2 and sys.argv[2] == 'r'
s = b[idx]['vertex_sequence']
if rev: s = s[::-1]
cnt = b[idx]['coordinate_counts']
light = sorted(range(9), key=lambda a: cnt[str(a)])[:3]
heavy = [a for a in range(9) if a not in light]
moves = [(s[i] ^ s[i+1]).bit_length() - 1 for i in range(len(s) - 1)]
lm = [m for m in moves if m in light]
lab = {}
for m in lm: lab.setdefault(m, len(lab))
word = ''.join(str(lab[m]) for m in lm)
L = sorted(lab, key=lambda m: lab[m])  # light axis for letter 0,1,2
def split(v):
    u = sum(((v >> a) & 1) << j for j, a in enumerate(heavy))
    f = sum(((v >> a) & 1) << j for j, a in enumerate(L))
    return u, f
f0 = split(s[0])[1]
segs = []; pf = None
for v in s:
    u, f = split(v); f ^= f0
    if f != pf: segs.append((f, [])); pf = f
    segs[-1][1].append(u)
lens = [len(x) for _, x in segs]
S = lens.index(max(lens))
p = segs[S][1]; u0 = p[0]
mv = [(p[i] ^ p[i+1]).bit_length() - 1 for i in range(len(p) - 1)]
perm = {}
for m in mv: perm.setdefault(m, len(perm))
for a in range(6): perm.setdefault(a, len(perm))
def T(u): return sum(((((u ^ u0) >> a) & 1) << perm[a]) for a in range(6))
print('word', word, 'fibres', [f for f, _ in segs])
print('lens', lens, 'sum', sum(lens), 'S', S)
print('REP', ' '.join(str(T(u)) for u in p))
# full snake mapped into fchain coordinates (vertex = T(u) | f<<6)
full = [T(split(v)[0]) | ((split(v)[1] ^ f0) << 6) for v in s]
print('FULL', ' '.join(map(str, full)))
# FIX lines: segment index and heavy path (fchain coordinates), for FIXFILE
if len(sys.argv) > 3:
    keep = [int(x) for x in sys.argv[3].split(',')]
    with open(sys.argv[4], 'w') as fo:
        for i in keep:
            fo.write(str(i) + ' ' + ' '.join(str(T(u)) for u in segs[i][1]) + '\n')
