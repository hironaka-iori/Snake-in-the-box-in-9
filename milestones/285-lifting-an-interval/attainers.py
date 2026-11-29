"""Identify all moves attaining each bank maximum in the independent trimmed-tail enumeration."""
import json
from lifts import HERE, input_paths, runs, apply_lifts, verify, save
from overlap import normal, transitions
def key(p):
    w=transitions(p)
    return min(normal(w),normal(w[::-1]))
if __name__=="__main__":
    data=json.loads((HERE/"lifts.json").read_bytes())
    bank={key(p):tag for tag,p in input_paths() if tag.startswith("191-")}
    result=[]
    for tag,p in input_paths():
        n=len(p)-1
        best=max(map(int,data["histograms"][str(n)]))
        if data["per_donor"][tag]["maximum"]!=best: continue
        removed=n+2-best
        for a in range(removed+1):
            b=n-removed+a
            occupied=set(p[a:b+1])
            for d in range(9):
                bit=1<<d
                for s,t in runs(p[a:b+1],bit):
                    good=[]
                    for k in range(a+s,a+t+1):
                        x=p[k]^bit
                        if x in occupied or any((x^(1<<j)) in occupied for j in range(9) if j!=d):
                            good=[]
                            continue
                        good.append(k)
                        for i in good[:-2]:
                            w=apply_lifts(p,a,b,bit,[(i,k)])
                            verify(w)
                            assert len(w)-1==best
                            result.append(dict(donor=tag,trim=[a,n-b],axis=d,interval=[i,k],path=w,matching_191=bank.get(key(w))))
    assert len(result)==sum(data["histograms"][n][str(max(map(int,data["histograms"][n])))] for n in data["histograms"])
    save(HERE/"attainers.json",result)
    print([(r["donor"],r["matching_191"]) for r in result])
