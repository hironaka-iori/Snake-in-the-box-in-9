"""Exhaust translation by three coordinate bits with independently ordered ports."""
from argparse import ArgumentParser
from itertools import combinations,permutations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip,json,runpy,subprocess,sys

HERE=Path(__file__).resolve().parent;M=HERE.parents[1]
sys.path.insert(0,str(M/"312-lifting-a-donor-interval/lifts"))
from lift import CSC,inputs,checked,key,save
from four_cube import paths
from four_more import source as old_source

def catalogue(length):
    archive=M/"300-recutting-188";read=runpy.run_path(str(archive/"free/lift.py"))["source_rows"]
    seen=set();names=[];source_index=-1
    for row in read(archive/"level-1.json.gz"):
        p=row["path"]
        if len(p)!=189:continue
        source_index+=1
        for offset in range(189-length):
            k=key(p[offset:offset+length+1])
            if k in seen:continue
            seen.add(k);names.append([source_index,offset])
    assert source_index==6557
    dest=HERE/f"windows-{length}.json.gz"
    dest.write_bytes(gzip.compress(json.dumps(names,separators=(",",":")).encode(),mtime=0))
    return names

def donors(bank,a,b):
    if bank.startswith("windows"):
        length=int(bank[7:]);f=HERE/f"windows-{length}.json.gz"
        refs=json.loads(gzip.decompress(f.read_bytes())) if f.exists() else catalogue(length)
        part=refs[a:b];first=part[0][0];q=old_source("pool188",first,part[-1][0]+1)[2]
        return 9,len(refs),[q[idx-first][cut:cut+length+1] for idx,cut in part],part
    if bank=="pool188":
        n,size,p=old_source(bank,a,b);return n,size,p,list(range(a,a+len(p)))
    if bank=="q4":return 4,1,[[0,1]],["one-edge donor"]
    if bank=="eight92":
        p=inputs("eight96")[1];uniq={}
        for k,q in enumerate(p):
            for l in range(5):
                w=q[l:l+93];uniq.setdefault(key(w),(w,[k,l]))
        data=list(uniq.values());return 8,len(data),[q for q,j in data[a:b]],[j for q,j in data[a:b]]
    if bank=="marked186":
        p=inputs("marked187")[1];uniq={}
        for j,q in enumerate(p):
            for l in range(2):
                v=q[l:l+187];uniq.setdefault(key(v),(v,[j,l]))
        data=list(uniq.values());return 9,len(data),[q for q,j in data[a:b]],[j for q,j in data[a:b]]
    n,allpaths=inputs(bank);return n,len(allpaths),allpaths[a:b],list(range(a,min(b,len(allpaths))))

def lifted(p,i,j,mask,left,right):
    return (p[:i+1]+[p[i]^left[0],p[i]^left[0]^left[1]]+[v^mask for v in p[i:j+1]]+
            [p[j]^right[0]^right[1],p[j]^right[0]]+p[j:])

def q4_comparison(actual):
    wild=[set() for _ in range(8)]
    for q in paths(7):
        for d in range(16):
            p=tuple(v^d for v in q)
            for i,T in enumerate(wild):T.add(p[:i]+p[i+1:])
    expected=set();count=0
    for axes in combinations((1,2,4,8),3):
        m=sum(axes);routes=list(permutations(axes))
        for i,j in ((0,0),(0,1),(1,1)):
            for a,l in enumerate(routes):
                for b,r in enumerate(routes):
                    count+=1;p=tuple(lifted([0,1],i,j,m,l,r))
                    if any(p[:v]+p[v+1:] in T for v,T in enumerate(wild)):expected.add((0,m,i,j,a,b))
    assert expected==actual,(expected-actual,actual-expected)
    return dict(placements=count,positives=len(expected),negatives=count-len(expected),labelled_optima=384)

def main(args):
    n,size,parents,provenance=donors(args.bank,args.start,args.stop)
    target=len(parents[0])+5;stop=n==9 and target>=192
    with TemporaryDirectory() as raw:
        w=Path(raw);exe=w/"six.exe";src=w/"paths";wins=w/"wins";stats=w/"stats"
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",HERE/"SixMore.cs"],check=True)
        src.write_text("\n".join(",".join(map(str,q)) for q in parents))
        subprocess.run(list(map(str,[exe,src,n,int(stop),wins,stats,int(not stop)])),check=True)
        examples=[];placements=set()
        for line in wins.read_text().splitlines():
            k,mask,i,j,a,b,edit,vs=line.split();k,mask,i,j,a,b,edit=map(int,(k,mask,i,j,a,b,edit))
            q=list(map(int,vs.split(",")));p=parents[k]
            axes=tuple(1<<t for t in range(n) if mask>>t&1);assert len(axes)==3
            routes=list(permutations(axes));left,right=routes[a],routes[b]
            orig=lifted(p,i,j,mask,left,right)
            assert [j for j,(v,u) in enumerate(zip(q,orig)) if v!=u]==([] if edit<0 else [edit])
            checked(q,n);assert len(q)==len(p)+6
            e=dict(donor=k+args.start,source=provenance[k],vertices=q,original=p,edges=target,mask=mask,
                   interval=[i,j],port_orders=[left,right],edited=edit)
            examples.append(e);placements.add((k,mask,i,j,a,b))
            if stop:save(HERE.parent/"longer-snake.json",e)
        names=("donor","scanned","base_stars_or_empty","orders_checked","defect_stars","pristine","repaired")
        rows=[dict(zip(names,map(int,line.split()))) for line in stats.read_text().splitlines()]
        assert len(rows)==len(parents) or stop and examples
        for rec,p in zip(rows,parents):
            rec["donor"]+=args.start;rec["intervals"]=comb(n,3)*comb(len(p)+1,2);rec["port_orders"]=36*rec["intervals"]
        totals={k:sum(r[k] for r in rows) for k in rows[0] if k!="donor"}
        ret=dict(bank=args.bank,source_edges=target-6,target=target,source_count=size,range=[args.start,args.start+len(parents)],
                 exhausted=not(stop and examples),totals=totals,rows=rows,examples=examples)
        if args.bank=="q4":ret["direct_comparison"]=q4_comparison(placements)
        save(HERE/f"{args.bank}-{args.start}-{args.start+len(parents)}.json",ret)
        print(args.bank,len(rows),size,totals,len(examples),flush=True)

if __name__=="__main__":
    p=ArgumentParser();p.add_argument("bank");p.add_argument("start",type=int);p.add_argument("stop",type=int)
    main(p.parse_args())
