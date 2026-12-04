"""Invert a released exterior vertex on known two-connector constructions."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import gzip
import json
import sys

HERE = Path(__file__).resolve().parent
M = HERE.parents[1]
PORTS = M / "313-three-coordinate-intervals/ports"
sys.path.insert(0, str(PORTS))
from ports import key, source
from verify_records import verify_path


def catalogue(bank):
    name = {"eight98":"reverse-eight98-1-gain30-arms1",
            "records":"reverse-records-131-gain20-arms1",
            "near190":"reverse-near190-1042-gain14-arms1"}[bank]
    data = json.loads(gzip.decompress((PORTS / (name + ".json.gz")).read_bytes()))
    if bank == "eight98":
        targets = [r["path"] for r in json.loads((M / "248-rooted-arm-capacity/parents.json").read_bytes())["rows"] if r["edges"]==98]
    else:
        _, _, targets = source(bank,0,1042)
    return data["dimension"], targets, data["examples"]


def compress(d, a, b, x):
    return d[:a+1] + [x] + d[b:]


def samples(bank, start, stop):
    dim, targets, examples = catalogue(bank)
    bits = [1<<i for i in range(dim)]
    counts = Counter()
    seen = {}
    best = {}
    for rid in range(start,min(stop,len(examples))):
        row = examples[rid]
        target = targets[row["record"]]
        donor = row["donor"]
        i,j = row["donor_interval"]
        s,t,u,v = row["record_port_indices"]
        mask = row["translation"]
        assert donor[i:j+1] == [x^mask for x in target[t:u+1]]
        at = {v:j for j,v in enumerate(donor)}
        # Every candidate has to obstruct the translated interval. Its two
        # surviving neighbours must both lie in one of the two exterior arms.
        sites = {x^bit for x in target[t:u+1] for bit in [0,*bits]}
        for x in sites:
            contacts = sorted(at[x^bit] for bit in bits if x^bit in at)
            for a,b in combinations(contacts,2):
                if not (b<=i or a>=j) or a+2>b:continue
                if x in at and not a<at[x]<b:continue
                if any(k<a or k>b for k in contacts):continue
                shift = b-a-2
                l,r = (i-shift,j-shift) if b<=i else (i,j)
                d = compress(donor,a,b,x)
                release = a+1
                assert release<l or release>r
                obstructed = [k for k in range(l,r+1) if (x^d[k]^mask).bit_count()<=1]
                assert obstructed
                counts["placements"]+=1
                at_port = l in obstructed or r in obstructed
                counts["obstructs_port"]+=at_port
                counts["third_long"]+=shift>0
                sig = key(d)
                if sig in seen:continue
                verify_path(d,dim)
                z,w = (a,b) if b<=i else (v+a-j,v+b-j)
                score=(len(d),int(at_port),int(shift>0))
                witness=dict(donor=d,record=row["record"],original_example=rid,
                             mask=mask,interval=[l,r],release=release,
                             target_ports=[s,t,u,v],target_gap=[z,w],
                             obstructed_indices=obstructed)
                seen[sig]=witness
                cat=(int(at_port),int(shift>0))
                if cat not in best or score>best[cat][0]:best[cat]=(score,witness)
    report=dict(bank=bank,scope=[start,min(stop,len(examples))],counts=counts,
                distinct_donors=len(seen),lengths=Counter(len(x['donor'])-1 for x in seen.values()),
                examples={str(k):w for k,(_,w) in best.items()})
    stub=f"{bank}-{start}-{min(stop,len(examples))}"
    (HERE/(stub+'.json')).write_text(json.dumps(report,separators=(',',':'))+'\n')
    (HERE/(stub+'-donors.json.gz')).write_bytes(gzip.compress(json.dumps(list(seen.values()),separators=(',',':')).encode(),mtime=0))
    print(stub,counts,len(seen),report["lengths"],flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('bank');p.add_argument('start',type=int);p.add_argument('stop',type=int)
    a=p.parse_args();samples(a.bank,a.start,a.stop)
