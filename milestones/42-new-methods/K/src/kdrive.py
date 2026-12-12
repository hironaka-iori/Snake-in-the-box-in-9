#!/usr/bin/env python3
"""Method K driver: build (snake, axis, side, released set) instances, run kcat, rebuild and verify.

Definitions (see README):
  axis e, fixed side s: native vertices = snake vertices with bit e == s.
  The snake splits into maximal runs; runs on side 1-s are 'returns' (O-runs).
  A released set R is a set of O-run indices (positions in the list of O-runs).
  Released O-runs become pieces: interior O-run seq[i..j] (0<i, j<N-1) -> piece with fixed terminals
  seq[i-1], seq[j+1], current length j-i+2 edges; an O-run at a snake end -> end piece.
  Optional 'ext' pieces: if a snake end lies on the native side, a free extension (L=0) of that end.
  Everything else stays fixed (in the same order).
"""
import os, sys, json, subprocess
HERE = os.path.dirname(os.path.abspath(__file__))
KCAT = os.path.join(HERE, 'kcat')

def is_snake(n, seq):
    s = set(seq)
    if len(s) != len(seq): return False
    pos = {v: i for i, v in enumerate(seq)}
    for i, v in enumerate(seq):
        if not 0 <= v < (1 << n): return False
        for d in range(n):
            j = pos.get(v ^ (1 << d))
            if j is not None and abs(i - j) != 1: return False
    return all(bin(seq[i] ^ seq[i+1]).count('1') == 1 for i in range(len(seq)-1))

def oruns(seq, e, s):
    """list of (i, j) index ranges of maximal runs with bit e != s"""
    out = []; i = 0; N = len(seq)
    while i < N:
        if ((seq[i] >> e) & 1) != s:
            j = i
            while j + 1 < N and ((seq[j+1] >> e) & 1) != s: j += 1
            out.append((i, j)); i = j + 1
        else: i += 1
    return out

def build_pieces(seq, ranges, ext=(False, False)):
    """ranges: list of (i,j) index ranges to release (disjoint). Returns pieces + fixed set."""
    N = len(seq); pieces = []; rel = set()
    for (i, j) in ranges:
        rel.update(range(i, j+1))
        if i > 0 and j < N-1: pieces.append((0, seq[i-1], seq[j+1], j-i+2, (i, j)))
        elif i == 0 and j < N-1: pieces.append((1, seq[j+1], -1, j+1, (i, j)))
        elif j == N-1 and i > 0: pieces.append((1, seq[i-1], -1, N-i, (i, j)))
        else: raise ValueError('whole snake released')
    if ext[0] and 0 not in rel: pieces.append((1, seq[0], -1, 0, (0, -1)))
    if ext[1] and N-1 not in rel: pieces.append((1, seq[N-1], -1, 0, (N, N-1)))
    fixed = [seq[k] for k in range(N) if k not in rel]
    return pieces, fixed

def run_kcat(n, fixed, pieces, target_total, cap=2000000, nodecap=0, timeout=None):
    inp = [f"{n} {len(fixed)}", " ".join(map(str, fixed)), str(len(pieces))]
    for (t, a, b, L, _) in pieces: inp.append(f"{t} {a} {b} {L}")
    inp.append(str(target_total)); inp.append(f"{cap} {nodecap}")
    try:
        r = subprocess.run([KCAT], input="\n".join(inp) + "\n", capture_output=True, text=True, timeout=timeout)
        return r.stdout
    except subprocess.TimeoutExpired:
        return "RESULT TIMEOUT\n"

def parse(out):
    res = {'pieces': [], 'cat': [], 'result': None, 'paths': {}}
    for line in out.splitlines():
        t = line.split()
        if not t: continue
        if t[0] == 'PIECE':
            d = dict(x.split('=') for x in t[2:]); res['pieces'].append(d)
        elif t[0] == 'CEIL': res['ceil'] = int(t[1]); res['ceil_complete'] = t[3].endswith('1')
        elif t[0] == 'CAT': res['cat'].append(line)
        elif t[0] == 'RESULT':
            res['result'] = t[1]
            if t[1] == 'SAT': res['total'] = int(t[2].split('=')[1])
        elif t[0] == 'PATH': res['paths'][int(t[1])] = [int(x) for x in t[2:]]
    return res

def rebuild(seq, pieces, paths):
    """replace released ranges by new paths; returns new vertex sequence"""
    N = len(seq); new = list(seq)
    # process from right to left by range start
    order = sorted(range(len(pieces)), key=lambda k: -pieces[k][4][0])
    for k in order:
        t, a, b, L, (i, j) = pieces[k]; p = paths[k]
        if t == 0: new[i:j+1] = p
        elif i == 0: new[0:j+1] = list(reversed(p))   # head piece (or head extension j=-1)
        else: new[i:j+1] = p                           # tail piece (or tail extension)
    return new

def solve(n, seq, ranges, target_edges, ext=(False, False), cap=2000000, nodecap=0, timeout=None):
    pieces, fixed = build_pieces(seq, ranges, ext)
    cur = len(seq) - 1
    T = sum(p[3] for p in pieces) + (target_edges - cur)
    out = run_kcat(n, fixed, pieces, T, cap, nodecap, timeout)
    r = parse(out); r['T'] = T; r['raw'] = out; r['npieces'] = len(pieces)
    r['Lsum'] = sum(p[3] for p in pieces)
    if r['result'] == 'SAT':
        new = rebuild(seq, pieces, r['paths'])
        r['newseq'] = new; r['valid'] = is_snake(n, new); r['new_edges'] = len(new) - 1
    return r
