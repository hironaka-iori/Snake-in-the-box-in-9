"""Contract all three-step port pairs in records and their one-position variants."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from six import HERE,M,CSC,inputs,key,checked,save,lifted
from scan import load

def main(a):
    if a.bank=="eight":
        n=8;records=[load(M/"276-partners-of-optimal-arms/input-arms.json")["published"]["Carlson"]["geometric_vertices"]]
    else:n,records=inputs("records")
    bank=records[a.start:a.stop];seen={};rows=[]
    with TemporaryDirectory() as raw:
        w=Path(raw);exe=w/"inverse.exe";s=w/"stats";p=w/"targets";out=w/"donors"
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",HERE/"Inverse.cs"],check=True)
        p.write_text("\n".join(",".join(map(str,q)) for q in bank))
        subprocess.run(list(map(str,[exe,p,n,out,s])),check=True)
        for line in out.read_text().splitlines():
            j,edit,v,i,t,m,vs=line.split();j,edit,v,i,t,m=map(int,(j,edit,v,i,t,m))
            q=list(map(int,vs.split(",")));checked(q,n);w=bank[j].copy()
            if edit>=0:w[edit]=v
            left=tuple(w[z]^w[z+1] for z in range(i,i+3))
            right=tuple(w[z]^w[z+1] for z in range(t,t+3))[::-1]
            assert set(left)==set(right) and len(set(left))==3 and sum(left)==m
            assert lifted(q,i,t-3,m,left,right)==w
            k=key(q);strict=0<i<=t-3<len(q)-1
            e=dict(target=j+a.start,source_vertices=q,interval=[i,t-3],strictly_internal=strict,
                   mask=m,left=left,right=right,target_edit=edit,intermediate_value=v)
            if k not in seen or strict and not seen[k]["strictly_internal"]:seen[k]=e
        for line in s.read_text().splitlines():
            j,variants,pairs,viable,valid,strict=map(int,line.split())
            rows.append(dict(target=j+a.start,variants=variants,pairs=pairs,viable=viable,valid=valid,strict=strict))
    assert len(rows)==len(bank)
    if a.bank=="eight":
        d=load(HERE/"inverse-eight.json")
        assert set(seen)=={key(r["source_vertices"]) for r in d["donors"]}
        assert rows[0]["pairs"]==d["candidate_pairs"] and rows[0]["valid"]==d["valid_placements"]
    ret=dict(bank=a.bank,range=[a.start,a.start+len(bank)],rows=rows,distinct_donors=len(seen),
        totals={k:sum(r[k] for r in rows) for k in rows[0] if k!="target"},donors=list(seen.values()))
    save(HERE/f"inverse-{a.bank}-{a.start}-{a.start+len(bank)}.json",ret)
    print(a.bank,ret["range"],ret["totals"],len(seen),flush=True)

if __name__=="__main__":
    p=ArgumentParser();p.add_argument("bank",choices=("eight","records"));p.add_argument("start",type=int);p.add_argument("stop",type=int)
    main(p.parse_args())
