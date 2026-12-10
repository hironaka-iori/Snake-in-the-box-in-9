#!/usr/bin/env python3
"""Exact plateau walk: from a 191, fix a random facet half (axis with small crossing count),
SAT-solve a different other half (>= MINDIFF Q8 vertices changed) of the same length, move
there, and on every NEW snake ask for a 192 with each half kept.  Resumable (state file).
usage: walk.py SEED STEPS TL"""
import sys, json, os, subprocess, random, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "../../40-lower-bound-search/src"))
from canon import canon
from check import check
seed = int(sys.argv[1]); STEPS = int(sys.argv[2]); TL = int(sys.argv[3])
rng = random.Random(seed * 7919 + int(time.time()))
bank = json.load(open(os.path.join(HERE, "../../../work/bank9.json")))
bankc = {canon(e["vertex_sequence"]) for e in bank}
LOG = os.path.join(HERE, f"walk_{seed}.log"); ST = os.path.join(HERE, f"walk_{seed}.state")
tmp = os.path.join(HERE, f".walk_{seed}_cur.txt"); tmpo = os.path.join(HERE, f".walk_{seed}_new.txt")
seen = set()
if os.path.exists(ST):
    cur = [int(t) for t in open(ST).read().split()]
else:
    cur = bank[rng.randrange(len(bank))]["vertex_sequence"]
def log(s):
    with open(LOG, "a") as f: f.write(s + "\n")
def kax(s, a): return sum(1 for j in range(len(s) - 1) if s[j] ^ s[j + 1] == 1 << a)
def hs(seq, a, side, extra, mindiff):
    open(tmp, "w").write(" ".join(map(str, seq)) + "\n")
    if os.path.exists(tmpo): os.remove(tmpo)
    r = subprocess.run(["timeout", str(TL), "python3", os.path.join(HERE, "halfsat.py"), "-1", str(a), str(side),
                        "--snake", tmp, "--extra", str(extra), "--mindiff", str(mindiff), "--tl", str(TL),
                        "--out", tmpo], capture_output=True, text=True)
    out = r.stdout.strip().replace("\n", " | ") or "TIMEOUT"
    new = None
    if os.path.exists(tmpo):
        new = [int(t) for t in open(tmpo).read().split(":")[1].split()]
    return out, new
for step in range(STEPS):
    axes = [a for a in range(9) if 2 <= kax(cur, a) <= 10]
    a = rng.choice(axes); side = rng.randrange(2); d = rng.choice([3, 5, 8, 12, 16, 24])
    lvl = 0 if len(cur) - 1 < 191 and rng.random() < 0.5 else -1   # 190 moves break rigidity
    out, new = hs(cur, a, side, lvl, d)
    log(f"step {step} move axis={a} side={side} mindiff={d}: {out}")
    if not new or check(9, new) is not None or len(new) - 1 < 190: continue
    c = canon(new); inb = c in bankc; fresh = c not in seen; seen.add(c)
    log(f"  new{len(new)-1} inbank={inb} freshclass={fresh} : {' '.join(map(str, new))}")
    cur = new; open(ST, "w").write(" ".join(map(str, cur)))
    if inb or not fresh: continue
    halves = [(a2, s2) for a2 in range(9) if 2 <= kax(cur, a2) <= 10 for s2 in (0, 1)]
    if len(cur) - 1 < 191: halves = rng.sample(halves, min(2, len(halves)))
    for a2, s2 in halves:
        if True:
            out, n2 = hs(cur, a2, s2, 1, 0)
            log(f"  q192 axis={a2} side={s2}: {out}")
            if n2 and len(n2) - 1 >= 192: log("FOUND192 " + " ".join(map(str, n2))); print("FOUND192", flush=True)
