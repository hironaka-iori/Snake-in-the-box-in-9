import json, time, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shadow_sat import run_one
from qsat import check
bank = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../work/bank9.json")))
t0 = time.time()
(st, p, it, c), n = run_one(bank, 0, 8, 192, 2, 7200)
msg = f"0:8 shadow={n} r=2 {st} iters={it} cuts={c} {time.time()-t0:.0f}s (rerun, TL=7200)"
if p:
    err = check(9, p); msg += f" edges={len(p)-1} check={'OK' if err is None else err} : " + " ".join(map(str, p))
print(msg, flush=True)
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "logs/shadow_192_2_rerun.txt"), "a").write(msg + "\n")
