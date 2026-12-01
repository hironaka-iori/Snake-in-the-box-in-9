"""Transfer forbidden contiguous intervals into the first vertices of either or both tails."""
from collections import Counter
from itertools import permutations
import json
import subprocess
import sys
from escape import HERE,PREV,archives,bridges,closure,latest,read
from bridge import parent

def checkpoint_prefixes():
    rev="01afcb56adfbcc81bd5ea802e58e585d908cdec4"
    prefix_path=(HERE/"prefix-191.jsonl").relative_to(HERE.parent.parent).as_posix()
    rows=subprocess.check_output(["git","show",rev+":"+prefix_path],cwd=HERE.parent.parent)
    return {r["id"] for r in map(json.loads,rows.splitlines()) if r["status"]=="excluded"}


def sources(target):
    bank={}
    def add(p,origin):
        key="".join(map(str,closure.shape(p)))
        bank.setdefault(key,(p,origin))
    for n in (8,16,32,56):
        c=read(PREV/f"prefix{n}.json")
        for k,r in latest(PREV/f"prefix{n}-at191.jsonl").items():
            if r["status"] in ("excluded","capacity"):
                add(c[k]["path"],f"295-prefix{n}")
    c=archives()[8][0]
    snapshot=checkpoint_prefixes()
    for k in latest(HERE/"prefix-191.jsonl"):
        if k in snapshot:
            add(c[k]["path"],"296-prefix8")
    q,a,b=parent()
    earlier=PREV.parent/"294-wider-free-block"
    for r in latest(earlier/"bridge-decisions.jsonl").values():
        if r["status"] in ("excluded","capacity"):
            add(q[a-r["left"]:b+r["right"]+1],"294-bridge")
    switched=q[:];switched[95]=305
    for r in latest(PREV/"repair.jsonl").values():
        if r["target"]<=target and r["status"] in ("excluded","capacity"):
            lo,hi=r["interval"];add(switched[lo:hi+1],"295-repair")
    if target>=192:
        c=read(PREV/"connectors.json")["classes"]
        for k,r in latest(PREV/"geodesic-face192.jsonl").items():
            if r["status"]=="excluded":
                add(c[k]["path"],"295-geodesic")
        for cname,lname in [("middles","middle"),("short-middles","short-middle"),("changed-middles","changed-middle")]:
            cat=read(earlier/(cname+".json"))
            cat=cat.get("classes",cat)
            for k,r in latest(earlier/(lname+"-decisions.jsonl")).items():
                if r["status"] in ("excluded","capacity","transferred"):
                    add(cat[k]["path"],"294-"+lname)
    return bank

def transfer(core,bank,radius):
    n=len(core)
    middle=set(core)
    sig=closure.signature
    coreword=closure.edges(core)
    indexed={}
    found={}
    for key,(original,tag) in bank.items():
        if len(original)>n+2*radius:continue
        for reverse in (False,True):
            p=original[::-1] if reverse else original
            w=closure.edges(p)
            for d in range(-radius,n+radius-len(p)+1):
                lo=max(d,0);end=min(n,d+len(p))
                if end-lo<2:continue
                j=lo-d
                index=(lo,end)
                if index not in indexed:
                    indexed[index]=sig(coreword[lo:end-1])
                want,new=indexed[index]
                actual,old=sig(w[j:j+end-lo-1])
                if actual!=want:continue
                free=sorted(set(range(9))-set(old))
                for images in permutations(sorted(set(range(9))-set(new))):
                    mapping=dict(zip(old,new));mapping.update(zip(free,images))
                    perm=[mapping[i] for i in range(9)]
                    translation=core[lo]^sum(1<<axis for i,axis in enumerate(perm) if p[j]&(1<<i))
                    mapped=closure.affine(p,w,perm,translation)
                    assert mapped[j:j+end-lo]==core[lo:end]
                    left=mapped[:j];right=mapped[j+end-lo:]
                    combined=left+core+right
                    # Every real completion has an induced union of the two overlapping runs.
                    if len(set(combined))!=len(combined):continue
                    vs=set(combined)
                    if sum(len(vs.intersection(closure.cube.NEAR[v])) for v in vs)!=2*(len(vs)-1):continue
                    mask=frozenset(mapped)-middle
                    if mask not in found:
                        found[mask]=dict(left=left,right=right,source=tag,key=key,reverse=reverse,
                                         start=d,perm=perm,translation=translation)
    kept={}
    for mask in sorted(found,key=lambda m:(len(m),sorted(m))):
        if not any(t<=mask for t in kept):
            kept[mask]=found[mask]
    return dict(alignments=len(found),minimal=list(kept.values()))

def main():
    t,radius=map(int,sys.argv[1:])
    bank=sources(t)
    results={b:transfer(p,bank,radius) for b,p in bridges().items()}
    result=dict(target=t,radius=radius,sources=len(bank),bridges=results)
    (HERE/f"patterns{t}.json").write_text(json.dumps(result,separators=(",",":"))+"\n")
    print("sources",len(bank))
    for b,r in results.items():
        counts=Counter((len(x["left"]),len(x["right"])) for x in r["minimal"])
        print(b,r["alignments"],len(r["minimal"]),sorted(counts.items()))

if __name__=="__main__":main()
