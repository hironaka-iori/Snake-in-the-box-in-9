#!/usr/bin/env python3
"""Q9 multi-release instances (method K).
For each bank snake, axis e, side s: O-runs = runs with bit e != s.
Two O-runs i, j INTERACT if, with both released, the free component (free vertices + their
terminals, terminals not propagating) reached from i's terminals meets the one reached from j's.
Non-interacting releases decompose exactly into single releases, so only connected subsets of the
interaction graph are run (sizes 2..KMAX).
Log: logs/multi/s{sid}.txt, one line per instance:  e s k1,k2,.. RESULT ceil T secs [extra]
Usage: q9multi.py BANK SIDS KHEAVY,KLIGHT TIMEOUT NPROC   (heavy = axis/side with >= 10 O-runs)
"""
import sys, os, json, time, itertools
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kdrive import *

N9 = 9
def comps(n, fixed, pieces):
    F = set(fixed)
    terms = {}
    for idx, (t, a, b, L, _) in enumerate(pieces):
        terms.setdefault(a, []).append(idx)
        if t == 0: terms.setdefault(b, []).append(idx)
    free = set()
    for v in range(1 << n):
        if v in F: continue
        if all(((v ^ (1 << d)) not in F) or ((v ^ (1 << d)) in terms) for d in range(n)): free.add(v)
    # union-find over free vertices; tag pieces per component
    lab = {}
    c = 0
    for v in free:
        if v in lab: continue
        stack = [v]; lab[v] = c
        while stack:
            x = stack.pop()
            for d in range(n):
                y = x ^ (1 << d)
                if y in free and y not in lab: lab[y] = c; stack.append(y)
        c += 1
    pc = [set() for _ in pieces]
    for tv, idxs in terms.items():
        for d in range(n):
            y = tv ^ (1 << d)
            if y in lab:
                for i in idxs: pc[i].add(lab[y])
    return pc

def interact(n, S, ri, rj):
    pieces, fixed = build_pieces(S, [ri, rj])
    pc = comps(n, fixed, pieces)
    return bool(pc[0] & pc[1])

def connected_subsets(adj, m, kmax):
    out = set()
    def grow(cur, frontier):
        if len(cur) >= 1: out.add(tuple(sorted(cur)))
        if len(cur) == kmax: return
        for x in sorted(frontier):
            if x <= min(cur): continue
            nc = cur | {x}
            key = tuple(sorted(nc))
            if key in seen: continue
            seen.add(key)
            grow(nc, (frontier | adj[x]) - nc)
    seen = set()
    for v in range(m):
        grow({v}, set(adj[v]))
    return sorted(out, key=lambda x: (len(x), x))

def task(args):
    sid, S, e, s, sub, timeout = args
    R = oruns(S, e, s)
    t0 = time.time()
    r = solve(N9, S, [R[k] for k in sub], 192, timeout=timeout)
    line = f"{e} {s} {','.join(map(str, sub))} {r['result']} ceil={r.get('ceil')} T={r['T']} {time.time()-t0:.2f}"
    cand = None
    if r['result'] == 'SAT':
        line += f" valid={r['valid']} edges={r['new_edges']}"
        if r['valid'] and r['new_edges'] >= 192: cand = r['newseq']
    return sid, line, cand

def main():
    bank = [d['vertex_sequence'] for d in json.load(open(sys.argv[1]))]
    sids = [int(x) for x in sys.argv[2].split(',')] if sys.argv[2] != 'all' else list(range(len(bank)))
    kmh, kml = map(int, sys.argv[3].split(',')); timeout = int(sys.argv[4]); nproc = int(sys.argv[5])
    os.makedirs('logs/multi', exist_ok=True); os.makedirs('results', exist_ok=True)
    tasks = []
    for sid in sids:
        S = bank[sid]; fn = f'logs/multi/s{sid}.txt'
        done = set()
        if os.path.exists(fn):
            for l in open(fn):
                t = l.split()
                if t[3] != 'TIMEOUT' or True: done.add((int(t[0]), int(t[1]), t[2]))
        for e in range(N9):
            for s in (0, 1):
                R = oruns(S, e, s)
                inner = [k for k in range(len(R))]
                m = len(R)
                if m > 40: continue
                adj = [set() for _ in range(m)]
                for i in range(m):
                    for j in range(i+1, m):
                        if interact(N9, S, R[i], R[j]): adj[i].add(j); adj[j].add(i)
                kmax = kmh if m >= 10 else kml
                if kmax == 0: continue
                for sub in connected_subsets(adj, m, kmax):
                    if (e, s, ','.join(map(str, sub))) in done: continue
                    tasks.append((sid, S, e, s, sub, timeout))
    print(f"{len(tasks)} tasks", flush=True)
    files = {}
    with Pool(nproc) as pool:
        for sid, line, cand in pool.imap_unordered(task, tasks, chunksize=1):
            if sid not in files: files[sid] = open(f'logs/multi/s{sid}.txt', 'a')
            files[sid].write(line + "\n"); files[sid].flush()
            if cand:
                open('results/candidate192.txt', 'a').write(f"BEST {len(cand)-1} : " + " ".join(map(str, cand)) + "\n")
                print("CANDIDATE", sid, line, flush=True)
main()
