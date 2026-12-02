"""Find how many of the two Q8 optimum arms need a genuine change."""
import json
import sys
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from splice import HERE,bank,steps,shape,directed,verify,save,CSC


def main():
    blocks="--blocks" in sys.argv
    dim,limit,donors,_=bank("outside8")
    first=json.loads((HERE/"outside8-any-all-46-46.json").read_bytes())
    q=next(r["vertices"] for r in first["examples"] if len(r["vertices"])==limit+1)
    verify(q,dim)
    w=steps(q);labels=list(donors)
    with TemporaryDirectory() as raw:
        t=Path(raw);f=t/"q";g=t/"donors";exe=t/"find.exe";out=t/"hits"
        f.write_text(",".join(map(str,w)),encoding="ascii")
        g.write_text("\n".join(",".join(map(str,steps(p))) for p in donors.values()),encoding="ascii")
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",HERE/"Control.cs"],check=True)
        subprocess.run([exe,f,g,out,str(dim),"6","blocks" if blocks else "single"],check=True)
        arms={}
        for row in out.read_text().splitlines():
            side,gap,n,kind,parent,off,rev,k,a,b,second=map(int,row.split())
            lo=gap if side==0 else len(w)-gap-n
            seq=w[lo:lo+n]
            if side==0:seq=seq[::-1]
            src=steps(donors[labels[parent]][off:off+n+1]);src=src[::-1] if rev else src
            revised=seq.copy()
            if kind==1:
                assert revised[k]==a;revised[k]=b
            if kind==2:
                revised[k:]=[b if x==a else a if x==b else x for x in revised[k:]]
            if kind==3:
                for j in (k,second):
                    assert revised[j] in (a,b);revised[j]=b if revised[j]==a else a
            assert directed(revised)==directed(src)
            arm=dict(free=gap,length=n,change=["none","substitution","suffix interchange","interior translation"][kind],
                donor=labels[parent],offset=off,reversed=bool(rev),position=k,axes=[a,b])
            if kind==3:arm["second_position"]=second
            arms.setdefault((side,gap,n),{})[labels[parent]]=arm
    def splits_from(allowed):
        splits=[]
        for (side,gap,n),left in arms.items():
            if side:continue
            choose=lambda d:min((r for k,r in d.items() if k in allowed),
                                key=lambda r:(r["change"]=="interior translation",r["change"]!="none"),default=None)
            a=choose(left)
            if not a:continue
            for right_gap in range(7):
                b=choose(arms.get((1,right_gap,len(w)-gap-n-right_gap),{}))
                if b:splits.append([a,b])
        return splits
    ranks=lambda pair:(-sum(r["change"]!="none" for r in pair),sum(r["free"] for r in pair),abs(pair[0]["length"]-pair[1]["length"]))
    splits=splits_from(set(labels))
    order=lambda p:(-sum(r["change"]=="interior translation" for r in p),*ranks(p))
    splits.sort(key=order)
    counts=[sum(-ranks(p)[0]==i for p in splits) for i in range(3)]
    best=[]
    for j,id1 in enumerate(labels):
        for id2 in labels[:j+1]:
            allowed={id1,id2}
            choices=splits_from(allowed)
            if choices:
                pair=min(choices,key=order)
                best.append((order(pair),sorted(allowed),pair))
    _,selected,pair=min(best,key=lambda s:(s[0],len(s[1]),s[1]))
    save(HERE/("control-blocks.json" if blocks else "control.json"),dict(donors=labels,dimension=dim,edges=limit,vertices=q,
        free_bounds=[0,6],minimum_arm=12,eligible_by_necessary_changes=counts,best=splits[0],
        eligible_by_necessary_interior_translations=[sum(sum(r["change"]=="interior translation" for r in p)==i for p in splits) for i in range(3)],
        selected_catalogue=selected,selected_witness=pair))
    print(counts,splits[0],selected,pair,flush=True)

if __name__=="__main__":main()
