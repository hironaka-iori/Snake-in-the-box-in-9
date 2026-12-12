#!/usr/bin/env python3
"""Find parameterized common substrings of bank transition sequences.
A stretch A.t[i:i+m] matches B.t[j:j+m] (B possibly reversed) if a coordinate
bijection pi maps B's letters to A's. Output JSON list of matches with m >= MINM:
(A, B, rev, i, j, m, pi_partial). Usage: align.py MINM out.json"""
import sys, json, os
from collections import defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
BANK = json.load(open(os.path.join(HERE, '../../../work/bank9.json')))
MINM = int(sys.argv[1]); out = sys.argv[2]
K = 12  # seed length
def trans(seq): return [ (seq[k] ^ seq[k+1]).bit_length() - 1 for k in range(len(seq)-1)]
seqs = []
for k, d in enumerate(BANK):
    v = d['vertex_sequence']
    seqs.append((k, 0, trans(v)))
    seqs.append((k, 1, trans(v[::-1])))
def canon(w):
    m = {}; return tuple(m.setdefault(c, len(m)) for c in w)
idx = defaultdict(list)
for (k, r, t) in seqs:
    for p in range(len(t) - K + 1):
        idx[canon(t[p:p+K])].append((k, r, p))
T = {(k, r): t for (k, r, t) in seqs}
res = {}
for key, occ in idx.items():
    if len(occ) < 2: continue
    fw = [o for o in occ if o[1] == 0]
    for (ka, _, i) in fw:
        ta = T[(ka, 0)]
        for (kb, rb, j) in occ:
            if kb == ka: continue
            tb = T[(kb, rb)]
            # extend: find maximal consistent stretch containing seed
            pi = {}; inv = {}
            ok = True
            for s in range(K):
                b, a = tb[j+s], ta[i+s]
                if pi.setdefault(b, a) != a or inv.setdefault(a, b) != b: ok = False; break
            if not ok: continue
            lo = 0
            while i-lo-1 >= 0 and j-lo-1 >= 0:
                b, a = tb[j-lo-1], ta[i-lo-1]
                if pi.get(b, a) != a or inv.get(a, b) != b: break
                pi[b] = a; inv[a] = b; lo += 1
            hi = K
            while i+hi < len(ta) and j+hi < len(tb):
                b, a = tb[j+hi], ta[i+hi]
                if pi.get(b, a) != a or inv.get(a, b) != b: break
                pi[b] = a; inv[a] = b; hi += 1
            m = lo + hi
            if m < MINM: continue
            key2 = (ka, kb, rb, i-lo, j-lo)
            if key2 in res: continue
            res[key2] = dict(A=ka, B=kb, rev=rb, i=i-lo, j=j-lo, m=m, delta=(i-lo)-(j-lo),
                             pi={str(b): a for b, a in pi.items()})
L = sorted(res.values(), key=lambda x: (-x['delta'], -x['m']))
json.dump(L, open(out, 'w'))
from collections import Counter
print(len(L), 'matches; delta>0:', sum(1 for x in L if x['delta'] > 0))
print('m dist', sorted(Counter(min(x['m'] // 10 * 10, 190) for x in L).items()))
print('delta dist (>0)', sorted(Counter(x['delta'] for x in L if x['delta'] > 0).items())[:40])
