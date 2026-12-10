#!/usr/bin/env python3
"""Half-fixed 192 query on NON-bank snakes (session D).
Sources: E/new190_canon.txt (non-bank 190 classes) + walk_*.log new190 lines (D's walk).
Deduplicated by canonical class (src/canon.py).  Instance = (class, axis, side): the snake's
vertex set on facet x_axis = side is fixed exactly (chosen and unchosen), the other facet is
free, and B's exact model (B/qsat.py: CaDiCaL with static 4/6-cycle cuts and lazy cycle
cuts) decides whether a snake with >= 192 edges exists.
usage: nonbank_sweep.py SHARD NSHARDS [WORKERS=4] [TL=600] [SET=v1|ext]
SET ext: the 304 further classes in inputs_ext.txt (collect_ext.py), log nonbank_ext_*.
Log: logs/nonbank_SHARD_of_NSHARDS.txt, one line per instance; resumable."""
import sys, os, glob, time
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "../B"))
sys.path.insert(0, os.path.join(HERE, "../../40-lower-bound-search/src"))
from canon import canon
from check import check


def sources():
    seqs = [list(map(int, l.split())) for l in open(os.path.join(HERE, "../E/new190_canon.txt")) if l.strip()]
    for f in sorted(glob.glob(os.path.join(HERE, "walk_*.log"))):
        for l in open(f):
            if l.strip().startswith("new190 inbank=False"):
                seqs.append(list(map(int, l.split(":", 1)[1].split())))
    out, seen = [], set()
    for s in seqs:
        if check(9, s) is not None:
            continue
        c = canon(s)
        if c in seen:
            continue
        seen.add(c); out.append(s)
    return out


def job(args):
    tag, seq, ax, t, tl = args
    from qsat import solve
    S = set(seq)
    fixed = {u: (u in S) for u in range(512) if (u >> ax) & 1 == t}
    nf = sum(fixed.values())
    k = sum(1 for i in range(len(seq) - 1) if seq[i] ^ seq[i + 1] == 1 << ax)
    t0 = time.time()
    st, p, it, cuts = solve(9, 192, fixed, tl)
    msg = f"{tag} edges={len(seq)-1} k={k} fixedverts={nf} {st} iters={it} cuts={cuts} {time.time()-t0:.0f}s"
    if p:
        err = check(9, p)
        msg += f" | len={len(p)-1} check={'OK' if err is None else err}"
        if err is None and len(p) - 1 >= 192:
            msg += " | FOUND192 " + " ".join(map(str, p))
    return msg


if __name__ == "__main__":
    W, NW = int(sys.argv[1]), int(sys.argv[2])
    nproc = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    tl = float(sys.argv[4]) if len(sys.argv) > 4 else 600
    SET = sys.argv[5] if len(sys.argv) > 5 else "v1"
    if SET == "ext":
        srcs = [list(map(int, l.split())) for l in open(os.path.join(HERE, "inputs_ext.txt")) if l.strip()]
    else:
        srcs = sources()
    jobs = [(f"{i}:{ax}:{t}", s, ax, t, tl) for i, s in enumerate(srcs) for ax in range(9) for t in (0, 1)]
    os.makedirs(os.path.join(HERE, "logs"), exist_ok=True)
    res = os.path.join(HERE, f"logs/nonbank_{W}_of_{NW}.txt" if SET == "v1" else f"logs/nonbank_ext_{W}_of_{NW}.txt")
    done = {l.split()[0] for l in open(res)} if os.path.exists(res) else set()
    mine = [j for n, j in enumerate(jobs) if n % NW == W and j[0] not in done]
    print(f"{len(srcs)} classes, {len(jobs)} instances, shard {W}/{NW}: {len(mine)} to do", flush=True)
    with Pool(nproc) as pool:
        for msg in pool.imap_unordered(job, mine):
            with open(res, "a") as f:
                f.write(msg + "\n")
            if "FOUND192" in msg:
                print(msg, flush=True)
                with open(os.path.join(HERE, "FOUND192.txt"), "a") as f:
                    f.write(msg + "\n")
