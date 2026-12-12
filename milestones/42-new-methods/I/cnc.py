#!/usr/bin/env python3
"""Cube-and-conquer over milestone 20's orbit model (SymModel) for reversal-symmetric snakes.

Cubes: canonical half-path prefixes v_0 = 0, v_1, ..., v_p (centralizer symmetry breaking: pairs
first touched in order, lower coordinate of a pair first, fixed coordinates first touched in
order; for w = 1 coordinate 2k (the flip) is excluded from the fixed chain and cannot be t_0).
Assumptions per cube: orbits of v_0..v_p selected; every neighbour of v_0..v_{p-1} that is not a
path neighbour has its orbit unselected. The union of cubes covers every class-(k, w) snake of the
given length (each such snake, after a centralizer image, has a canonical prefix).
Restart-safe: one JSON line per cube in the log; logged cubes are skipped.
Usage: cnc.py --k K --edges N --depth P --tl SEC --workers W --log FILE
"""
import argparse
import json
import multiprocessing as mp
import os
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '../../20-lower-bound-search/scripts'))
from sym3 import SymModel, make_g, is_snake  # noqa: E402


def canon_ok(ts, n, k, w):
    seen = set()
    fixed = [d for d in range(2 * k, n) if not (w and d == 2 * k)]
    for d in ts:
        if d < 2 * k:
            p = d // 2
            if d % 2 == 1 and (d - 1) not in seen:
                return False
            if p > 0 and (2 * p - 2) not in seen:
                return False
        elif d in fixed:
            j = fixed.index(d)
            if j > 0 and fixed[j - 1] not in seen:
                return False
        seen.add(d)
    return True


def full_seq(half, g, w):
    if w == 0:
        return [g(v) for v in reversed(half[1:])] + half
    return [g(v) for v in reversed(half)] + half


def prefixes(n, k, w, depth):
    g, pi, c = make_g(n, k, w)
    out = []

    def rec(ts, half):
        seq = full_seq(half, g, w)
        if len(set(seq)) != len(seq) or not is_snake(seq, n):
            return
        if len(ts) == depth:
            out.append(list(ts))
            return
        for d in range(n):
            if ts and d == ts[-1]:
                continue
            ts2 = ts + [d]
            if not canon_ok(ts2, n, k, w):
                continue
            rec(ts2, half + [half[-1] ^ (1 << d)])
    rec([], [0])
    return out


def cube_assumptions(M, ts, n, w):
    half = [0]
    for d in ts:
        half.append(half[-1] ^ (1 << d))
    g = M.g
    pos, neg = set(), set()
    for v in half:
        pos.add(M.orb[v])
    for i in range(len(half) - 1):
        v = half[i]
        nbrs = {half[i + 1]}
        if i > 0:
            nbrs.add(half[i - 1])
        else:
            nbrs.add(g(half[1]) if w == 0 else g(0))
        for d in range(n):
            u = v ^ (1 << d)
            if u not in nbrs:
                neg.add(M.orb[u])
    assert not (pos & neg)
    return sorted(pos) + [-x for x in sorted(neg)]


def worker(args, q, lock):
    n, k, w = args.n, args.k, 0 if (args.edges + 1) % 2 else 1
    M = SymModel(n, k, w, args.edges + 1, q4=True)
    while True:
        item = q.get()
        if item is None:
            break
        idx, ts = item
        t0 = time.time()
        st, path = M.run(args.tl, assumptions=cube_assumptions(M, ts, n, w))
        rec = dict(n=n, k=k, w=w, edges=args.edges, cube=idx, prefix=ts, status=st,
                   time=round(time.time() - t0, 1), cuts=M.cuts, pid=os.getpid())
        if path:
            rec['path'] = path
        with lock:
            with open(args.log, 'a') as f:
                f.write(json.dumps(rec) + '\n')
        if path:
            outd = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results')
            with open(os.path.join(outd, f'candidate{args.edges}.txt'), 'a') as f:
                f.write(' '.join(map(str, path)) + '\n')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--n', type=int, default=9)
    ap.add_argument('--k', type=int, required=True)
    ap.add_argument('--edges', type=int, required=True)
    ap.add_argument('--depth', type=int, default=4)
    ap.add_argument('--tl', type=float, default=600)
    ap.add_argument('--workers', type=int, default=4)
    ap.add_argument('--log', required=True)
    ap.add_argument('--count', action='store_true')
    ap.add_argument('--limit', type=int, default=0)
    ap.add_argument('--stride', type=int, default=1)
    args = ap.parse_args()
    w = 0 if (args.edges + 1) % 2 else 1
    cubes = prefixes(args.n, args.k, w, args.depth)
    if args.count:
        print(len(cubes))
        return
    done = set()
    if os.path.exists(args.log):
        for line in open(args.log):
            r = json.loads(line)
            done.add(tuple(r['prefix']))
    todo = [(i, ts) for i, ts in enumerate(cubes) if tuple(ts) not in done and i % args.stride == 0]
    if args.limit:
        todo = todo[:args.limit]
    print(f'class ({args.k},{w}) N={args.edges} depth={args.depth}: {len(cubes)} cubes, {len(todo)} to do',
          flush=True)
    q = mp.Queue()
    for it in todo:
        q.put(it)
    for _ in range(args.workers):
        q.put(None)
    lock = mp.Lock()
    ps = [mp.Process(target=worker, args=(args, q, lock)) for _ in range(args.workers)]
    for p in ps:
        p.start()
    for p in ps:
        p.join()


if __name__ == '__main__':
    main()
