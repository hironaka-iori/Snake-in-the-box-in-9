#!/usr/bin/env python3
"""Compare fchain against brute-force per-word maxima: fchain at V=max must find a snake (checked),
at V=max+1 must find none.  usage: selftest.py D L brutefile [limit]"""
import sys, subprocess, random, os
sys.path.insert(0, '../../40-lower-bound-search/src')
from check import check
D, L, f = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
lim = int(sys.argv[4]) if len(sys.argv) > 4 else 10**9
rows = [l.split() for l in open(f)]
random.seed(1); random.shuffle(rows); rows = rows[:lim]
bad = 0
for w, m in rows:
    m = int(m)
    for V, want in ((m, True), (m + 1, False)):
        out = subprocess.run([os.environ.get('FCH', './fchain'), str(D), str(L), w, str(V), '-1'], capture_output=True, text=True).stdout
        sols = [list(map(int, l.split()[1:])) for l in out.splitlines() if l.startswith('SOL')]
        ok = bool(sols) == want
        if sols:
            s = sols[0]; err = check(D + L, s)
            if err or len(s) < V: ok = False; print('BADSOL', w, V, err, len(s))
        if not ok: bad += 1; print('MISMATCH', w, m, V, want, out.strip().splitlines()[-1])
print('tested', len(rows), 'words, mismatches', bad)
