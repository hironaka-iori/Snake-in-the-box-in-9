#!/usr/bin/env python3
"""Exact segment-window neighbourhood with a FREE light sub-word.
For a seed (Q6xQ3 snake), choose a window of W consecutive segments [st, st+W-1]. Keep every other
segment (heavy paths and fibres). Replace the window's light sub-walk (W-1 moves from fibre a=g_st to
b=g_{st+W-1}) by EVERY Q3 walk of m moves from a to b, m in MS, and decide exactly (fchain FIXFILE)
whether the window can be refilled to reach V vertices in total.
usage: lns2.py SEEDFILE W MS(comma list of move counts, e.g. 5,7) V LOG [P] [timeout]"""
import sys, subprocess, os, tempfile, itertools
from concurrent.futures import ThreadPoolExecutor
from seedseg import decompose
seedf, W, MS, V, log = sys.argv[1], int(sys.argv[2]), [int(x) for x in sys.argv[3].split(',')], int(sys.argv[4]), sys.argv[5]
P = int(sys.argv[6]) if len(sys.argv) > 6 else 4
TO = int(sys.argv[7]) if len(sys.argv) > 7 else 600
SCR = '/tmp/claude-0/s/403759844644/scratchpad'
done = set()
if os.path.exists(log):
    for l in open(log):
        if l.startswith('INST'): done.add(l.split()[1])
jobs = []
for line in open(seedf):
    p = line.split(); name = p[1]; s = list(map(int, p[2:]))
    word, segs = decompose(s)
    M = len(segs)
    for st in range(0, M - W + 1):
        en = st + W - 1
        a, b = segs[st][0], segs[en][0]
        for m in MS:
            for mv in itertools.product(range(3), repeat=m):
                f = a
                for c in mv: f ^= 1 << c
                if f != b: continue
                sub = ''.join(map(str, mv))
                key = f"{name}:{st}:{W}:{sub}"
                if key in done: continue
                nw = word[:st] + sub + word[en:]
                fixed = [(i, pts) for i, (fb, pts) in enumerate(segs) if i < st] + \
                        [(i - W + (m + 1), pts) for i, (fb, pts) in enumerate(segs) if i > en]
                jobs.append((key, nw, fixed))
print(len(jobs), 'jobs', flush=True)
def run(job):
    key, nw, fixed = job
    fd, fn = tempfile.mkstemp(suffix='.fix', dir=SCR if os.path.isdir(SCR) else None)
    with os.fdopen(fd, 'w') as f:
        for i, pts in fixed: f.write(f"{i} {' '.join(map(str, pts))}\n")
    env = dict(os.environ, FIXFILE=fn, LF='1')
    try:
        r = subprocess.run(['./fchain_dev', '6', '3', nw or '-', str(V), '0', '0', '1', '1'], env=env,
                           capture_output=True, text=True, timeout=TO)
        out = r.stdout; status = 'DONE'
    except subprocess.TimeoutExpired:
        out = ''; status = 'TIMEOUT'
    os.unlink(fn)
    sol = [l for l in out.splitlines() if l.startswith('SOL')]
    d = [l for l in out.splitlines() if l.startswith('DONE')]
    return f"INST {key} word={nw} {status} sols={len(sol)} {d[0] if d else ''}\n" + (sol[0] + '\n' if sol else '')
with ThreadPoolExecutor(P) as ex:
    for res in ex.map(run, jobs):
        with open(log, 'a') as f: f.write(res)
        if '\nSOL' in res: print('FOUND', res.split()[1], flush=True)
