"""Search for a snake retaining an interval, optionally requiring a return through three sites."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(next(HERE.parent.glob("282-*"))))
from middles import check, compact, read, rebuild, save, solve, uncontacted

def parent():
    rows = read(next(HERE.parent.glob("282-*")) / "geometry.json")
    return next(r["middle"] for r in rows.values() if r["archived_191_count"] == 84)

def decide(folder, ledger, tag, core, target, seconds, required=(), forbidden=()):
    check(core)
    with TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        verifier, trimmer = rebuild.masks.compilers(scratch)
        entry = ledger.setdefault(tag, dict(core=core, cases={}))
        assert entry["core"] == core
        for majority in ((0,1) if target % 2 == 0 else (0,)):
            key = str(majority)
            if entry["cases"].get(key, {}).get("status") in ("excluded", "witness"):
                continue
            case = solve(core, target, majority, folder, scratch, verifier, seconds, required, forbidden)
            compact(core, case, folder, scratch, verifier, trimmer)
            entry["cases"][key] = case
            save(folder / "decisions.json", ledger)
            print(tag, majority, case["status"], flush=True)
            if case["status"] == "witness":
                path = case["path"]
                assert len(path) == len(set(path)) == target+1
                assert set(required) <= set(path) and not set(forbidden).intersection(path)
                assert all(((a^b).bit_count()==1)==(j==i+1) for i,a in enumerate(path) for j,b in enumerate(path) if j>i)
                break

if __name__ == "__main__":
    m = parent()[:94]
    u = uncontacted(m)
    assert u == [12,28,29]
    pins = [12,28,29,268,285]
    assert all((v^w).bit_count()==1 for v,w in zip([268,12,28,29],[12,28,29,285]))
    out = HERE / "decisions.json"
    ledger = read(out) if out.exists() else {}
    for target in map(int,sys.argv[1:]):
        decide(HERE, ledger, str(target), m, target, 18, required=pins)
        if any(r["status"]=="witness" for r in ledger[str(target)]["cases"].values()): break
