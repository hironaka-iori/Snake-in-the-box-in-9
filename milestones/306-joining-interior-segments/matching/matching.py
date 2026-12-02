"""Calculate the local mask and matching bound for each unordered projection."""
from pathlib import Path
from collections import Counter, defaultdict
import argparse
import csv
import gzip
import hashlib
import json
from itertools import combinations
import math
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "milestones/305-rebuilding-the-middle/translated"))
from slide import banks, CSC

def main(group, private):
    seeds, ids, _, source, n = banks(group)
    if group == "q8":
        entry = json.loads((ROOT / "milestones/276-partners-of-optimal-arms/input-arms.json").read_bytes())
        seeds.append(entry["published"]["Carlson"]["geometric_vertices"])
        ids.append("Carlson")
    with tempfile.TemporaryDirectory() as raw:
        temp=Path(raw)
        bank=temp/"paths"; result=temp/"rows.csv"; executable=temp/"matching.exe"
        bank.write_text("\n".join(",".join(map(str, q)) for q in seeds)+"\n",encoding="ascii")
        subprocess.run([CSC,"/nologo","/optimize+","/out:"+str(executable),HERE/"FibreMatching.cs"],check=True)
        subprocess.run([executable,bank,str(n),str(private),result],check=True)
        data=result.read_bytes(); rows=list(csv.DictReader(data.decode().splitlines()))
        bank_hash=hashlib.sha256(bank.read_bytes()).hexdigest()
    assert len(rows) == len(seeds)*math.comb(n,private)
    histogram=Counter(); by_donor=defaultdict(list); by_length=defaultdict(list); improvement=Counter()
    for row in rows:
        donor=int(row["donor"]); axes=int(row["axes_mask"]); upper=int(row["upper"])
        length=len(seeds[donor])-1
        assert length == int(row["donor_edges"]) <= upper
        histogram[upper]+=1
        by_donor[donor].append((upper,axes)); by_length[length].append(upper)
        improvement[int(row["ordinary"])+int(row["site_capacity"])-upper]+=1
    assert all(len(v)==math.comb(n,private) for v in by_donor.values())
    name=f"{group}-omit{private}"
    (HERE/(name+".csv.gz")).write_bytes(gzip.compress(data,compresslevel=6,mtime=0))
    summary=dict(group=group,dimension=n,omitted=private,donor_ids=ids,
        family="all lifts of the unordered projected crossing multigraph with the projected endpoint counts fixed",
        source=source.name,donor_sha256=bank_hash,program_sha256=hashlib.sha256((HERE/"FibreMatching.cs").read_bytes()).hexdigest(),
        rows=len(rows),csv_sha256=hashlib.sha256(data).hexdigest(),upper_by_length={l:dict(sorted(Counter(v).items())) for l,v in by_length.items()},
        improvement_over_fibre_only=dict(sorted(improvement.items())),
        smallest_upper_per_donor=dict(sorted(Counter(min(v)[0] for v in by_donor.values()).items())),
        first_minimum_examples=[r for r in rows if int(r["upper"])==min(histogram)][:3])
    (HERE/(name+".json")).write_text(json.dumps(summary,indent=2)+"\n",encoding="ascii")
    print(name,"rows",len(rows),"upper",min(histogram),max(histogram),"maximum matching improvement",max(improvement),flush=True)

if __name__=="__main__":
    a=argparse.ArgumentParser()
    a.add_argument("group",choices=("q8","records","short"));a.add_argument("omitted",type=int,choices=(2,3))
    args=a.parse_args();main(args.group,args.omitted)
