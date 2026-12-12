#!/usr/bin/env python3
"""Exact segment-window neighbourhood search: for a seed snake (Q6xQ3), keep all segments
except a window of W consecutive segments, and let fchain decide exactly whether the window can be
refilled (same light word) to reach V vertices. usage: lns.py SEEDFILE W V LOG [P] [timeout]"""
import sys, subprocess, os, tempfile
from concurrent.futures import ThreadPoolExecutor
from seedseg import decompose
seedf, W, V, log = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
P = int(sys.argv[5]) if len(sys.argv) > 5 else 4
TO = int(sys.argv[6]) if len(sys.argv) > 6 else 600
done = set()
if os.path.exists(log):
    for l in open(log):
        if l.startswith('INST'): done.add(l.split()[1])
jobs = []
only = set(open(os.environ['ONLY']).read().split()) if os.environ.get('ONLY') else None
for line in open(seedf):
    p = line.split(); name = p[1]; s = list(map(int, p[2:]))
    word, segs = decompose(s)
    M = len(segs)
    for st in range(0, M - W + 1):
        key = f"{name}:{st}:{W}"
        if key in done: continue
        if only is not None and key not in only: continue
        jobs.append((key, word, segs, st))
def run(job):
    key, word, segs, st = job
    fd, fn = tempfile.mkstemp(suffix='.fix', dir='/tmp/claude-0/s/403759844644/scratchpad' if os.path.isdir('/tmp/claude-0/s/403759844644/scratchpad') else None)
    with os.fdopen(fd, 'w') as f:
        for i, (fib, pts) in enumerate(segs):
            if st <= i < st + W: continue
            f.write(f"{i} {' '.join(map(str, pts))}\n")
    env = dict(os.environ, FIXFILE=fn, LF='1')
    try:
        r = subprocess.run(['./fchain_dev', '6', '3', word or '-', str(V), '0', '0', '1', '1'], env=env,
                           capture_output=True, text=True, timeout=TO)
        out = r.stdout; status = 'DONE'
    except subprocess.TimeoutExpired:
        out = ''; status = 'TIMEOUT'
    os.unlink(fn)
    sol = [l for l in out.splitlines() if l.startswith('SOL')]
    d = [l for l in out.splitlines() if l.startswith('DONE')]
    return f"INST {key} word={word} {status} sols={len(sol)} {d[0] if d else ''}\n" + (sol[0] + '\n' if sol else '')
with ThreadPoolExecutor(P) as ex:
    for res in ex.map(run, jobs):
        with open(log, 'a') as f: f.write(res)
        if 'SOL' in res: print('FOUND', res.split()[1], flush=True)
