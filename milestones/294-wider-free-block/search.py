"""Apply the full-cube threshold to the eight wider placements on the marked seed."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "292-rebuilding-a-free-block"))
import closure
from proof_volumes import ProofVolumes

def main():
    dim,path = closure.donors()["changed-9"]
    out = HERE/"decisions.jsonl"
    prior = {r["id"]:r for r in map(json.loads,out.read_bytes().splitlines())} if out.exists() else {}
    volumes = ProofVolumes(HERE/"certificates.zip")
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        tools = closure.cube.rebuild.masks.compilers(work)
        for case in closure.cases("changed-9",dim,path,16,80,12):
            if prior.get(case["id"],{}).get("status") in ("excluded","witness"):
                continue
            case["target"] = 192
            r = closure.decision(case,int(sys.argv[1]),work,tools,volumes)
            with out.open("a",encoding="utf8") as log:
                log.write(json.dumps(r,separators=(",",":"))+"\n")
            print(case["start"], r["status"],flush=True)
            if r["status"]=="witness":
                break
if __name__=="__main__":
    main()
