"""Determine the exact optima of the shortened gaps that admit a lift."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
from release import HERE, decide, reference, released, rebuild, save

seed = json.loads((HERE/"seeds.json").read_bytes())["9"]
feasible = [r for r in map(json.loads,(HERE/"9--2-any.jsonl").read_bytes().splitlines()) if r["status"]=="witness"]
table = []
with TemporaryDirectory() as temp:
    scratch = Path(temp)
    tools = rebuild.masks.compilers(scratch)
    for r in feasible:
        left, right, placements = released(seed["q"],r["parity"],r["index"],-2)
        ref, pins = reference(placements,seed["axis"],9)
        low, high = r["length"], 191
        attempts = []
        while low < high:
            target = (low+high+1)//2
            row = decide(HERE,ref,seed["axis"],9,pins,target,0,scratch,tools,20)
            row.pop("changed",None)
            attempts.append(row)
            if row["status"] == "witness":
                low = row["length"]
            elif row["status"] == "excluded":
                high = target-1
            else:
                break
        table.append(dict(parity=r["parity"],index=r["index"],lower=low,upper=high,decisions=attempts))
save(HERE/"shortened-optima.json",table)
print([(r["index"],r["lower"],r["upper"]) for r in table])
