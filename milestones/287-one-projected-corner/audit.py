"""Reconstruct the opposite square corner and verify the saved ceiling for every trimmed interval."""
from collections import Counter
import json
from corners import HERE,donors,project,save
import runpy
replay_window=runpy.run_path(str(next(HERE.parent.glob("286-*/replay.py"))))["replay_window"]

def audit(q,axis,dim,centre,bound,stats):
    p=q[::-1]
    centre=len(q)-1-centre
    index={v:i for i,v in enumerate(p)}
    earlier=[sum(1<<i for j in range(dim) if j!=axis and (i:=index.get(v^(1<<j),k))<k-1) for k,v in enumerate(p)]
    stats["intervals"]+=centre*(len(p)-1-centre)
    for l in range(centre):
        if len(p)-l-1+(len(p)-l+1)//2<=bound:break
        bad=0;window=0;low=(1<<l)-1
        for r in range(l,len(p)):
            mark=1<<r
            window|=mark
            hit=earlier[r]&~low
            if hit:bad|=hit|mark
            free=window^bad
            if r>centre and r-l+free.bit_count()>bound:
                replay_window(l,r,free,bad,earlier,bound,stats)

if __name__=="__main__":
    result=json.loads((HERE/"corners.json").read_bytes())["axes"]
    stats=Counter()
    for tag,d,donor,axis in donors():
        q=project(donor,axis);rec=result[tag][str(axis)]
        before=stats["intervals"]
        for i,bound in enumerate(rec["lengths"],1):
            alt=q[i-1]^q[i]^q[i+1]
            left=next((j+1 for j in range(i-1,-1,-1) if q[j]==alt),0)
            right=next((j for j in range(i+1,len(q)) if q[j]==alt),len(q))
            changed=q[left:i]+[alt]+q[i+1:right]
            assert len(set(changed))==len(changed)
            audit(changed,axis,d,i-left,190 if bound is None else bound,stats)
            stats["corners"]+=1
        assert stats["intervals"]-before==rec["windows"]
    save(HERE/"audit.json",stats)
    print(stats)
