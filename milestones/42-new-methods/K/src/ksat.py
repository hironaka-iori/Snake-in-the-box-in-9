#!/usr/bin/env python3
"""SAT assembly for large release sets (method K).
Release set = all O-runs of a given interaction component (or all O-runs) of (snake, axis e, side s).
Windows (a,b) = (i-1, j+1) for O-run (i,j)  (a=-1 / b=N at snake ends). Engine: jrepair.repair (J's encoding).
Superset releases relax subsets, so UNSAT here settles every subset of the released runs.
Log: logs/sat/s{sid}.txt: 'e s kind runs RESULT secs'
Usage: ksat.py BANK SIDS TIMEOUT NPROC [kinds: all,conn1,conn2,two]
"""
import sys, os, json, time
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kdrive import oruns, is_snake
import jrepair

def windows_of(S, ranges):
    """merge released index ranges into maximal intervals -> J windows (a, b) with free interior"""
    N = len(S); rel = set()
    for (i, j) in ranges: rel.update(range(i, j + 1))
    if len(rel) >= N: return None
    out = []; k = 0
    while k < N:
        if k in rel:
            j = k
            while j + 1 < N and j + 1 in rel: j += 1
            out.append((k - 1, j + 1)); k = j + 1
        else: k += 1
    return out

def nruns(S, e, s):
    """native runs (bit e == s) = O-runs of the opposite side"""
    return oruns(S, e, 1 - s)

def release_ranges(S, kind, e, s, ks):
    if kind == 'all': return [oruns(S, e, s)[k] for k in ks]
    if kind in ('conn1', 'conn2'):  # all O-runs of (e,s) plus native runs ks
        return oruns(S, e, s) + [nruns(S, e, s)[k] for k in ks]
    if kind == 'two':  # ks = (e2, s2): all O-runs of (e,s) and of (e2,s2)
        return oruns(S, e, s) + oruns(S, ks[0], ks[1])
    raise ValueError(kind)

def task(a):
    sid, S, e, s, kind, ks, timeout = a
    t0 = time.time()
    W = windows_of(S, release_ranges(S, kind, e, s, ks))
    if W is None: return sid, f"{e} {s} {kind} {','.join(map(str, ks))} SKIP 0", None
    st, path = jrepair.repair(9, S, W, 192, time_budget=timeout)
    line = f"{e} {s} {kind} {','.join(map(str, ks))} {st} {time.time()-t0:.1f}"
    cand = None
    if st == 'SAT' and is_snake(9, path) and len(path) - 1 >= 192: cand = path; line += f" edges={len(path)-1}"
    return sid, line, cand

def main():
    bank = [d['vertex_sequence'] for d in json.load(open(sys.argv[1]))]
    sids = [int(x) for x in sys.argv[2].split(',')] if sys.argv[2] != 'all' else list(range(len(bank)))
    timeout = int(sys.argv[3]); nproc = int(sys.argv[4])
    kinds = sys.argv[5].split(',') if len(sys.argv) > 5 else ['all']
    os.makedirs('logs/sat', exist_ok=True); os.makedirs('results', exist_ok=True)
    tasks = []
    for sid in sids:
        S = bank[sid]; fn = f'logs/sat/s{sid}.txt'; done = set()
        if os.path.exists(fn):
            for l in open(fn):
                t = l.split(); done.add((int(t[0]), int(t[1]), t[2], t[3]))
        # (e,s) whose 'all' release timed out: supersets (conn1/conn2/two) are skipped (harder relaxations)
        hard = set()
        if os.path.exists(fn):
            for l in open(fn):
                t = l.split()
                if t[2] == 'all' and t[4] == 'TIMEOUT': hard.add((int(t[0]), int(t[1])))
        for e in range(9):
            for s in (0, 1):
                R = oruns(S, e, s)
                if (e, s) in hard and kinds != ['all']: continue
                light = len(R) < 10   # connector phases only on heavy (e, s): light ones time out
                key = lambda kind, ks: (e, s, kind, ','.join(map(str, ks)))
                NR = nruns(S, e, s)
                if 'conn1' in kinds and not light:
                    for k in range(len(NR)):
                        if key('conn1', [k]) not in done: tasks.append((sid, S, e, s, 'conn1', [k], timeout))
                if 'conn2' in kinds and not light:
                    for k1 in range(len(NR)):
                        for k2 in range(k1 + 1, len(NR)):
                            if key('conn2', [k1, k2]) not in done: tasks.append((sid, S, e, s, 'conn2', [k1, k2], timeout))
                if 'two' in kinds:
                    for e2 in range(e + 1, 9):
                        for s2 in (0, 1):
                            if (e2, s2) in hard: continue
                            if key('two', [e2, s2]) not in done: tasks.append((sid, S, e, s, 'two', [e2, s2], timeout))
                if 'all' in kinds:
                    ks = list(range(len(R)))
                    # whole snake on one side cannot be released if it is a single O-run covering everything
                    if len(R) == 1 and R[0] == (0, len(S) - 1): continue
                    if (e, s, 'all', ','.join(map(str, ks))) not in done:
                        tasks.append((sid, S, e, s, 'all', ks, timeout))
    print(len(tasks), 'tasks', flush=True)
    files = {}
    with Pool(nproc) as pool:
        for sid, line, cand in pool.imap_unordered(task, tasks, chunksize=1):
            files.setdefault(sid, open(f'logs/sat/s{sid}.txt', 'a')).write(line + "\n"); files[sid].flush()
            print(sid, line, flush=True)
            if cand:
                open('results/candidate192.txt', 'a').write(f"BEST {len(cand)-1} : " + " ".join(map(str, cand)) + "\n")
                print("CANDIDATE", sid, line, flush=True)
main()
