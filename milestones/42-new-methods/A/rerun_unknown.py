"""Re-solve UNKNOWN instances of a drive.py log with a longer timeout. Usage: rerun_unknown.py inlog outlog timeout workers"""
import sys, json, os
from multiprocessing import Pool
from screwsat import solve
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../40-lower-bound-search/src"))
from check import check
inlog, outlog, to, W = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
done = set()
if os.path.exists(outlog):
    done = {json.loads(l)["key"] for l in open(outlog)}
tasks = [json.loads(l) for l in open(inlog)]
tasks = [r for r in tasks if r["st"] == "UNKNOWN" and r["key"] not in done]  # input order kept
def run(r):
    n, N, perm, mask, m = r["key"].split(":")
    st, seq = solve(int(n), int(N), [int(x) for x in perm.split(",")], int(mask), int(m), to)
    return dict(key=r["key"], K=r["K"], m=r["m"], st=st, ok=(check(int(n), seq) or "OK") if seq else None, seq=seq)
with Pool(W) as p, open(outlog, "a") as f:
    for res in p.imap_unordered(run, tasks):
        f.write(json.dumps(res) + "\n"); f.flush()
