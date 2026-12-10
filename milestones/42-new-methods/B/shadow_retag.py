#!/usr/bin/env python3
"""Rerun chosen shadow_sat cases (tags k:ax) with a longer time limit, in parallel.
usage: shadow_retag.py TAGFILE L R TL [WORKERS=nproc] [LOGNAME=retag]
Output lines (same format as shadow_sat) go to logs/shadow_L_R_retag_TL.txt; resumable
(tags already present in that log are skipped).  A verified SAT snake is also appended to
FOUND192.txt (in this directory)."""
import sys, os, json, time
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from shadow_sat import run_one
from qsat import check

BANK = None

def work(a):
    global BANK
    tag, L, r, tl = a
    if BANK is None:
        BANK = json.load(open(os.path.join(HERE, "../../../work/bank9.json")))
    k, ax = map(int, tag.split(":"))
    t0 = time.time()
    (st, p, it, cuts), nsh = run_one(BANK, k, ax, L, r, tl)
    msg = f"{tag} shadow={nsh} r={r} {st} iters={it} cuts={cuts} {time.time()-t0:.0f}s"
    ok = False
    if p:
        err = check(9, p)
        ok = err is None
        msg += f" edges={len(p)-1} check={'OK' if ok else err} : " + " ".join(map(str, p))
    return msg, (p if ok else None), tag

if __name__ == "__main__":
    tagfile = sys.argv[1]; L = int(sys.argv[2]); r = int(sys.argv[3]); tl = float(sys.argv[4])
    nw = int(sys.argv[5]) if len(sys.argv) > 5 else os.cpu_count()
    tags = [t for t in open(tagfile).read().split() if t]
    name = sys.argv[6] if len(sys.argv) > 6 else "retag"
    res = os.path.join(HERE, f"logs/shadow_{L}_{r}_{name}_{int(tl)}.txt")
    done = set()
    if os.path.exists(res):
        done = {l.split()[0] for l in open(res) if l.strip()}
    todo = [(t, L, r, tl) for t in tags if t not in done]
    print(f"{len(todo)} tags to run ({len(done)} done), {nw} workers", flush=True)
    with Pool(nw) as pool:
        for msg, p, tag in pool.imap_unordered(work, todo, chunksize=1):
            print(msg, flush=True)
            with open(res, "a") as f: f.write(msg + "\n")
            if p:
                with open(os.path.join(HERE, "FOUND192.txt"), "a") as f:
                    f.write(f"{tag} L={L} r={r}: " + " ".join(map(str, p)) + "\n")
