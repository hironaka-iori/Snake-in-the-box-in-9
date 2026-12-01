"""Optimise each entire eligible facet run while preserving its actual crossings."""
import argparse
from collections import Counter,defaultdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
PREV=HERE.parent.parent/"296-escaping-inherited-prefixes"
sys.path.insert(0,str(PREV))
from witness_audit import check_path

CSC=Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")
JOIN=HERE.parent/"join"
SOURCES=("perturbed-192-near2.json","extended-192-near3.json")
ADJ=[{v^(1<<i) for i in range(8)} for v in range(256)]
NEAR=[{v^(1<<i) for i in range(9)} for v in range(512)]


def reachable(start,allowed):
    queue=[start]
    seen={start}
    for v in queue:
        new=(ADJ[v]&allowed)-seen
        seen.update(new);queue.extend(new)
    return seen


def corridor(start,end,allowed):
    """Keep exactly the blocks on the route from start to end in the block-cut tree."""
    if start==end or len(allowed)<2:return {start}
    depth={};low={};edges=[];blocks=[]
    def dfs(v,parent):
        depth[v]=low[v]=len(depth)
        for w in sorted(ADJ[v]&allowed):
            if w==parent:continue
            if w not in depth:
                edges.append((v,w));dfs(w,v);low[v]=min(low[v],low[w])
                if low[w]>=depth[v]:
                    block=set()
                    while True:
                        edge=edges.pop();block.update(edge)
                        if edge==(v,w):break
                    blocks.append(block)
            elif depth[w]<depth[v]:
                edges.append((v,w));low[v]=min(low[v],depth[w])
    dfs(start,None)
    belong=defaultdict(list)
    for i,vertices in enumerate(blocks):
        for v in vertices:belong[v].append(i)
    tree=defaultdict(set)
    for v,bs in belong.items():
        if len(bs)>1:
            for b in bs:tree[b].add(~v);tree[~v].add(b)
    a=~start if len(belong[start])>1 else belong[start][0]
    b=~end if len(belong[end])>1 else belong[end][0]
    queue=[a];previous={a:None}
    for u in queue:
        if u==b:break
        for w in tree[u]-previous.keys():previous[w]=u;queue.append(w)
    result={start,end}
    while b is not None:
        if b>=0:result.update(blocks[b])
        b=previous[b]
    return result


def prepare(p,lo,hi):
    layer=p[lo]>>8
    outside=set(p[:lo]+p[hi+1:])
    ports=[]
    if lo:ports.append((p[lo],p[lo-1]))
    if hi<len(p)-1:ports.append((p[hi],p[hi+1]))
    assert ports and all(v^w==256 for v,w in ports)
    for v,w in ports:
        if v in outside or NEAR[v]&outside!={w}:
            return dict(status="port_collision",port=v,unwanted=sorted((NEAR[v]&outside)-{w})),None
    free={v for v in range(256) if (v+256*layer) not in outside and not NEAR[v+256*layer]&outside}
    fixed=[v&255 for v,w in ports]
    free.update(fixed)
    reach=reachable(fixed[0],free)
    initial=len(reach)
    if len(fixed)==2:
        if fixed[1] not in reach:return dict(status="disconnected_ports"),None
        reach=corridor(fixed[0],fixed[1],reach)
    candidates=[]
    for flip in range(len(fixed)):
        origin=fixed[flip]
        end=fixed[1-flip]^origin if len(fixed)==2 else -1
        domain=tuple(sorted(v^origin for v in reach))
        candidates.append(((domain,end,193-len(outside)),origin,(lo==0) if len(fixed)==1 else bool(flip)))
    key,shift,reverse=min(candidates)
    return dict(layer=layer,ports=[v for v,w in ports],translation=shift,reverse=reverse,
                reachable_vertices=initial,corridor_vertices=len(reach)),key


def inputs():
    jobs={};rows=[];walks={};eligible_walks=Counter();files={}
    for source in SOURCES:
        content=(JOIN/source).read_bytes()
        files[source]=sha256(content).hexdigest()
        data=json.loads(content)
        for n,raw in enumerate(data["near"]):
            p=raw["path"];ch=raw["chords"]
            if len(p)<193 or len(ch)>2:continue
            assert len(p)==len(set(p)) and all((x^y).bit_count()==1 for x,y in zip(p,p[1:]))
            pos={v:i for i,v in enumerate(p)}
            actual=sorted((i,pos[w]) for i,v in enumerate(p) for w in NEAR[v] if pos.get(w,-1)>i+1)
            assert actual==sorted(map(tuple,ch))
            if not ch:raise ValueError(f"Source already contains a verified longer snake at {source} {n}")
            walks[source,n]=p
            eligible_walks[source,len(ch)]+=1
            priority=0 if source==SOURCES[0] and len(ch)==1 else (
                     1 if len(ch)==1 and 0<ch[0][0]<ch[0][1]<len(p)-1 else 2 if len(ch)==1 else 3)
            lo=0
            for j in range(1,len(p)+1):
                if j<len(p) and p[j]>>8==p[lo]>>8:continue
                hi=j-1
                if all(any(lo<=i<=hi for i in chord) for chord in ch):
                    desc,key=prepare(p,lo,hi)
                    meta=dict(source=source,walk=n,original_edges=len(p)-1,chords=ch,run=[lo,hi],
                              retained_components=int(lo>0)+int(j<len(p)),**desc)
                    if key is not None:
                        if key not in jobs:jobs[key]=dict(id=-1,priority=priority)
                        jobs[key]["priority"]=min(priority,jobs[key]["priority"])
                    rows.append((meta,key))
                lo=j
    ordered=sorted(jobs,key=lambda k:(jobs[k]["priority"],len(k[0]),k[1],k[2],k[0]))
    for i,key in enumerate(ordered):jobs[key]["id"]=i
    return rows,walks,ordered,jobs,files,eligible_walks


def main(args):
    rows,walks,order,jobs,files,pop=inputs()
    out=HERE/args.output
    source=HERE/"facet_run.cs"
    found={}
    print("Eligible runs",len(rows),"distinct labelled residual problems",len(order),flush=True)
    with TemporaryDirectory(prefix="snake298-facet-run-") as tmp:
        temp=Path(tmp);exe=temp/"search.exe";data=temp/"input.txt"
        subprocess.run([str(CSC),"/nologo","/optimize+","/out:"+str(exe),str(source)],check=True)
        data.write_text("\n".join(f"{jobs[k]['id']} {k[1]} {k[2]} "+",".join(map(str,k[0])) for k in order)+"\n",encoding="ascii")
        call=[exe,data,args.budgets,args.seconds,args.seed]
        with subprocess.Popen(list(map(str,call)),stdout=subprocess.PIPE,text=True) as proc:
            for line in proc.stdout:
                i,status,upper,n,p=line.strip().split("|")
                seq=list(map(int,p.split(","))) if p else []
                key=order[int(i)]
                if seq:
                    check_path(seq)
                    assert seq[0]==0 and (key[1]<0 or seq[-1]==key[1]) and set(seq)<=set(key[0])
                found[int(i)]=dict(status=status,upper_vertices=int(upper),nodes=int(n),replacement=seq)
            if proc.wait():raise RuntimeError("Native full-run reconstruction failed")
    cases=[];witnesses=[]
    for row,key in rows:
        if key is None:cases.append(row);continue
        i=jobs[key]["id"]
        if i not in found:
            cases.append(dict(**row,problem=i,status="unvisited"));continue
        native=found[i]
        replacement=[(v^row["translation"])+(row["layer"]<<8) for v in native["replacement"]]
        if row["reverse"]:replacement.reverse()
        p=walks[row["source"],row["walk"]]
        lo,hi=row["run"]
        q=p[:lo]+replacement+p[hi+1:] if replacement else []
        if q:check_path(q)
        status=native["status"]
        upper=native["upper_vertices"]+len(p)-(hi-lo+1)-1
        if status=="exact":upper=len(q)-1
        if status=="capacity":assert upper<192
        if status=="witness":
            assert len(q)>=193
            witnesses.append(dict(source=row["source"],walk=row["walk"],run=[lo,hi],edges=len(q)-1,path=q))
        cases.append(dict(**row,problem=i,status=status,attained_edges=len(q)-1,upper_edges=upper))
    report=dict(settings=vars(args),source_sha256=files,native_sha256=sha256(source.read_bytes()).hexdigest(),
                eligible_walks={f"{s}:{n}":v for (s,n),v in pop.items()},eligible_runs=len(rows),
                distinct_problems=len(order),status=dict(Counter(r["status"] for r in cases)),
                cases=cases,problems=found,witnesses=witnesses)
    tmp=out.with_suffix(".tmp");tmp.write_text(json.dumps(report,separators=(",",":"))+"\n",encoding="utf8");tmp.replace(out)
    print(report["status"],"witnesses",len(witnesses),flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--budgets",default="400,6000,120000")
    ap.add_argument("--seconds",type=int,default=68)
    ap.add_argument("--seed",type=int,default=298)
    ap.add_argument("--output",default="facet-runs.json")
    main(ap.parse_args())
