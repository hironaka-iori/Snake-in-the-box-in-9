"""Connect all mandatory components, allowing arbitrary routing and free extensions at both ends."""
import argparse
from collections import Counter
from itertools import permutations
from tempfile import TemporaryDirectory
import subprocess
from scan import HERE,CSC,donors,forest,vertices,load,save

def canonical(q,face,n):
    options=[]
    for seq in (q,q[::-1]):
        axis=[(v^u).bit_length()-1 for v,u in zip(seq,seq[1:])]
        mapping={};word=bytes(mapping.setdefault(x,len(mapping)) for x in axis)
        missing=[a for a in range(n) if a not in mapping]
        for order in permutations(missing):
            for j,x in enumerate(order):mapping[x]=n-len(order)+j
            def image(v):return sum(1<<mapping[a] for a in range(n) if v>>a&1)
            options.append((word,tuple(sorted(image(v^seq[0]) for v in face))))
    return min(options)

def main(a):
    n,bank=donors(a.bank);items=[];seen=set()
    for pattern in a.inputs:
        for f in sorted(HERE.glob(pattern)):
            d=load(f);assert d["bank"]==a.bank
            for t in d["cases"]:
                l,r=t["interval"];q=bank[t["source"]][l:r+1]
                face=set(vertices(t["mask"],t["axes"],t["fixed"]))
                required=set(face)
                if "extra" in t:
                    z,y=t["extra"];required.update(bank[t["source"]][z:y+1])
                k=canonical(q,required,n)
                if k in seen:continue
                seen.add(k)
                comps=forest(required|set(q),n)
                core=next(c for c in comps if q[0] in c)
                assert set(q)<=set(core)
                pieces=[core]+[c for c in comps if c is not core]
                items.append((t,pieces))
    items.sort(key=lambda pair:(-pair[0]["occupancy"],pair[0]["components"],-len(pair[1][0])))
    if a.take:items=items[:a.take]
    with TemporaryDirectory() as raw:
        from pathlib import Path
        w=Path(raw);ex=w/"join.exe";data=w/"data";paths=w/"paths";s=w/"summary"
        data.write_text("\n".join("|".join(",".join(map(str,c)) for c in cs) for _,cs in items))
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{ex}",HERE/"Join.cs"],check=True)
        subprocess.run(list(map(str,[ex,data,n,a.cap,0,paths,s,a.harvest])),check=True)
        examples=[]
        for row in paths.read_text().splitlines():
            ix,used,length,vs=row.split();ix,used,length=map(int,(ix,used,length))
            t,cs=items[ix];q=list(map(int,vs.split(",")));assert len(q)==len(set(q))==length+1
            assert all((v^u).bit_count()==1 for v,u in zip(q,q[1:]))
            assert len(forest(q,n))==1
            F=set(vertices(t["mask"],t["axes"],t["fixed"]));full=F<=set(q)
            assert full or length>=192
            assert not full or {v for v in q if v&~t["axes"]==t["fixed"]}==F
            original=bank[t["source"]][t["interval"][0]:t["interval"][1]+1]
            assert any(original==seq[i:i+len(original)] for seq in (q,q[::-1]) for i in range(len(seq)-len(original)+1))
            if "extra" in t and full:
                z,y=t["extra"];extra=bank[t["source"]][z:y+1]
                assert any(extra==seq[i:i+len(extra)] for seq in (q,q[::-1]) for i in range(len(seq)-len(extra)+1))
            e=dict(edges=length,vertices=q,source=t,whole_face=full)
            if length>=192:save(HERE.parent/"longer-snake.json",e)
            examples.append(e)
        counts=[list(map(int,line.split())) for line in s.read_text().splitlines()]
        assert len(counts)==len(items) or examples and examples[-1]["edges"]>=192
        report=dict(bank=a.bank,inputs=a.inputs,cap=a.cap,unique_cases=len(items),states=sum(row[1] for row in counts),
            capped=sum(r[2] for r in counts),complete=sum(not r[2] for r in counts),
            best=max((r[-1] for r in counts),default=-1),
            maxima=dict(Counter(r[-1] for r in counts)),examples=examples,
            cases=[dict(configuration=items[i][0],states=states,capped=bool(c),best_face_snake=m) for i,states,c,m in counts],harvest=a.harvest)
        save(HERE/(a.name+".json"),report)
        print({k:v for k,v in report.items() if k not in ("cases","examples","maxima")},flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("bank");p.add_argument("name");p.add_argument("inputs",nargs="+")
    p.add_argument("--cap",type=int,default=150000);p.add_argument("--take",type=int,default=0)
    p.add_argument("--harvest",type=int,default=192)
    main(p.parse_args())
