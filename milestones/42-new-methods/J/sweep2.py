#!/usr/bin/env python3
"""Two-window SAT repair sweep over bank snakes (restart-safe).
Usage: sweep2.py L TIMEOUT [NPROC] [snake ids...]
Every pair of disjoint windows (a, a+L) and (a2, a2+L), a in [-1, N-1-L]
(a = -1: free head, a+L = N: free tail), a2 >= a+L+1, is freed and SAT asks
for a snake with >= 192 edges. Log: logs/L{L}/s{id}.txt, 'a1 a2 STATUS secs'."""
import sys, os, json, time, subprocess
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from repair import repair, is_snake
ROOT = os.path.abspath(os.path.join(HERE, '../../..'))
BANK = json.load(open(os.path.join(ROOT, 'work/bank9.json')))
TARGET = 192

def found(k, wins, path, tag):
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    fn = os.path.join(HERE, 'results', 'candidate192.txt')
    with open(fn, 'a') as f:
        f.write(f'# {tag} snake {k} windows {wins}\n')
        f.write(f'BEST {len(path)-1} : ' + ' '.join(map(str, path)) + '\n')
    out = subprocess.run(['python3', os.path.join(ROOT, 'milestones/40-lower-bound-search/src/check.py'), '9', fn],
                         capture_output=True, text=True).stdout
    print(f'!!!!! FOUND {len(path)-1} snake {k} {wins}\n{out}', flush=True)

def run_snake(args):
    k, L, T = args
    seq = BANK[k]['vertex_sequence']; N = len(seq)
    d = os.path.join(HERE, 'logs', f'L{L}'); os.makedirs(d, exist_ok=True)
    fn = os.path.join(d, f's{k}.txt')
    done = set()
    if os.path.exists(fn):
        for line in open(fn):
            p = line.split()
            if len(p) >= 3: done.add((int(p[0]), int(p[1])))
    starts = list(range(-1, N - L))
    cnt = {}
    with open(fn, 'a') as f:
        for a in starts:
            for a2 in starts:
                if a2 < a + L + 1: continue
                if (a, a2) in done: continue
                t = time.time()
                st, path = repair(9, seq, [(a, a + L), (a2, a2 + L)], TARGET, time_budget=T)
                f.write(f'{a} {a2} {st} {time.time()-t:.2f}\n'); f.flush()
                cnt[st] = cnt.get(st, 0) + 1
                if st == 'SAT':
                    found(k, [(a, a + L), (a2, a2 + L)], path, f'sweep2 L{L}')
    return k, cnt

if __name__ == '__main__':
    L = int(sys.argv[1]); T = float(sys.argv[2])
    nproc = int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    ids = [int(x) for x in sys.argv[4:]] or list(range(len(BANK)))
    with Pool(nproc) as pool:
        for k, cnt in pool.imap_unordered(run_snake, [(k, L, T) for k in ids]):
            print(time.strftime('%H:%M:%S'), 'snake', k, cnt, flush=True)
