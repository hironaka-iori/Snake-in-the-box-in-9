"""Independent upper-bound replay by linear equations on the parity loss in each free gap."""
import json
from collections import Counter
from project import HERE, inputs, save, verify

def gaps(bits):
    while bits:
        pos=(bits&-bits).bit_length()-1
        shifted=bits>>pos
        width=(shifted^(shifted+1)).bit_length()-1
        yield pos,width
        bits^=((1<<width)-1)<<pos

def replay_window(l,r,free,bad,earlier,bound,stats):
    runs=list(gaps(free))
    upper=r-l+sum((width+1)//2 for _,width in runs)
    if upper<=bound:return
    stats["linear_systems"]+=1
    inner=[(i,w) for i,w in runs if i>l and i+w-1<r]
    g=len(inner)
    lowmask=(1<<g)-1
    high=1<<g
    basis={}
    ends=[0]*(r+1)
    parities=[0]*(r+1)
    count=0;par=0
    for i in range(l,r+1):
        if count<g and i==sum(inner[count]):
            par^=((inner[count][1]+1)//2)&1
            count+=1
        ends[i]=count;parities[i]=par
    assert count==g
    window=((1<<(r-l+1))-1)<<l
    for j in range(l,r+1):
        others=earlier[j]&window
        while others:
            b=others&-others
            others-=b;i=b.bit_length()-1
            row=((1<<ends[j])-(1<<ends[i]))|((1^parities[i]^parities[j])<<g)
            while row&lowmask:
                k=(row&lowmask).bit_length()-1
                if k not in basis:
                    basis[k]=row
                    break
                row^=basis[k]
            else:
                if row==high:
                    stats["inconsistent"]+=1
                    return
    params=[i for i in range(g) if i not in basis]
    stats["max_free_variables"]=max(stats["max_free_variables"],len(params))
    pivots=sorted(basis)
    best=upper+1
    for f in range(1<<len(params)):
        value=sum(((f>>i)&1)<<k for i,k in enumerate(params))
        for k in pivots:
            eq=basis[k]
            value|=(((eq>>g)^((eq&value).bit_count()&1))&1)<<k
        best=min(best,value.bit_count())
    assert upper-best<=bound,(l,r,upper,best,bound)
    stats["consistent"]+=1

def check_axis(p,axis,d,bound,stats):
    bit=1<<axis
    # Reverse the input so each interval is considered in the other order.
    base=[]
    for v in reversed(p):
        v=v&~bit
        if not base or v!=base[-1]:base.append(v)
    assert len(base)==len(set(base))
    index={v:i for i,v in enumerate(base)}
    earlier=[]
    for j,v in enumerate(base):
        earlier.append(sum(1<<i for b in range(d) if b!=axis and (i:=index.get(v^(1<<b),j))<j-1))
    n=len(base)
    stats["all_windows"]+=n*(n+1)//2
    for l in range(n):
        if n-l-1+(n-l+1)//2<=bound:break
        bad=0
        window=0
        prefix=(1<<l)-1
        for r in range(l,n):
            mark=1<<r
            window|=mark
            conflicts=earlier[r]&~prefix
            if conflicts:bad|=conflicts|mark
            free=window^bad
            if r-l+free.bit_count()>bound:
                replay_window(l,r,free,bad,earlier,bound,stats)
if __name__=="__main__":
    rows=json.loads((HERE/"projection-results.json").read_bytes())["rows"]
    stats=Counter()
    for tag,d,p in inputs():
        for axis in range(d):
            res=rows[tag][str(axis)]
            path=res.get("path",p)
            assert len(path)-1==res["maximum"]
            if "path" in res:verify(path)
            check_axis(p,axis,d,res["maximum"],stats)
    save(HERE/"independent-replay.json",stats)
    print(stats)
