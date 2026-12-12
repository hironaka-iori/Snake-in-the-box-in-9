#!/usr/bin/env python3
"""Q9: single-release instances. Log: logs/single/s{sid}.txt lines 'e s k L free max result secs'"""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kdrive import *
bank = [d['vertex_sequence'] for d in json.load(open(sys.argv[1]))]
sids = [int(x) for x in sys.argv[2].split(',')]
os.makedirs('logs/single', exist_ok=True)
for sid in sids:
    S = bank[sid]; fn = f'logs/single/s{sid}.txt'
    done = set()
    if os.path.exists(fn):
        for l in open(fn): t = l.split(); done.add((int(t[0]), int(t[1]), int(t[2])))
    f = open(fn, 'a')
    for e in range(9):
        for s in (0, 1):
            R = oruns(S, e, s)
            for k, rg in enumerate(R):
                if (e, s, k) in done: continue
                t0 = time.time()
                r = solve(9, S, [rg], 192, timeout=int(os.environ.get("KT","60")))
                p = r['pieces'][0] if r['pieces'] else {}
                line = f"{e} {s} {k} {rg[1]-rg[0]+1} {p.get('free')} {p.get('max')} L={r['Lsum']} {r['result']} {time.time()-t0:.2f}"
                if r['result'] == 'SAT':
                    line += f" valid={r['valid']} edges={r['new_edges']}"
                    if r['valid'] and r['new_edges'] >= 192:
                        os.makedirs('results', exist_ok=True)
                        open('results/candidate192.txt', 'a').write(f"BEST {r['new_edges']} : " + " ".join(map(str, r['newseq'])) + "\n")
                f.write(line + "\n"); f.flush()
