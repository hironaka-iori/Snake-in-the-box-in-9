"""List all possible first far neighbours at the mandatory tips of the infeasible Q6 return."""
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
d=json.loads((HERE/'q6.json').read_bytes())
q=next(r['return_path'] for r in json.loads((HERE/'q6-all-returns.json').read_bytes()) if r['maximum']<0)
near={u for r in d['other_native'] for u in r}|set(q)
N={v:{v^(1<<b) for b in range(6)} for v in range(64)}
out={}
for extra in [[20],[36],[20,36]]:
    F={0,12,24,40,*extra}
    occupied=near|F
    saturated={v for v in occupied if len(N[v]&occupied)==2}
    allowed={v for v in range(0,64,2) if v not in occupied and len(N[v]&occupied)<=2
             and not N[v]&saturated and v not in {20,36}-set(extra)}
    out[','.join(map(str,extra))]={v:sorted(N[v]&allowed) for v in sorted(F)}
(HERE/'q6-blocked-ports.json').write_text(json.dumps(out,indent=1)+'\n')
