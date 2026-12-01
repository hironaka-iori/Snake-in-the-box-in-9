"""Search both unrestricted tails of every shortest middle at the 192-edge threshold."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
from collections import Counter
import json
import sys
from tail_partition import HERE, closure, ProofVolumes, allowed_and_bound

def run(seconds, lo, hi):
    data=json.loads((HERE/"connectors.json").read_bytes())["classes"]
    log=HERE/"free-tails.jsonl"
    known={r["id"]:r for r in map(json.loads,log.read_bytes().splitlines())} if log.exists() else {}
    volumes=ProofVolumes(HERE/"free-tails-proofs.zip")
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        tools=closure.cube.rebuild.masks.compilers(work)
        for key in sorted(data)[lo:hi]:
            if known.get(key,{}).get("status") in ("witness","excluded","capacity"):
                continue
            p=data[key]["path"]
            possible,bound=allowed_and_bound(p,False)
            if bound<192:
                r=dict(id=key,target=192,status="capacity",edge_upper=bound)
            else:
                job=dict(id=key,path=p,dimension=9,blocks=[(0,len(p)-1)],target=192,edge_upper=bound)
                with patch.object(closure.degree_model,"possibilities",return_value=possible):
                    r=closure.decision(job,seconds,work,tools,volumes)
            with log.open("a",encoding="utf8") as f:
                f.write(json.dumps(r,separators=(",",":"))+"\n")
            known[key]=r
            if r["status"]=="witness":
                closure.cube.verify(r["path"])
                assert set(p)<=set(r["path"])
                break
    print(dict(Counter(r["status"] for r in known.values())))

if __name__=="__main__":
    run(float(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
