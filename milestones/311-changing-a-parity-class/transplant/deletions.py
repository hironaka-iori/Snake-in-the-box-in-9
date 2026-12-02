"""Reconnect the prescribed face after a fixed number of possibly scattered deletions."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations,permutations,product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,sys
from repair import HERE,M,PREV
from scan import CSC,load,save
from witness import checked

def allowed(q,F,K):
    marked={i for i,v in enumerate(q) if v in F};outside=set(range(len(q)))-marked
    near={i for i,v in enumerate(q) if (v^9).bit_count()==1}
    assert set(F)-set(q)=={9} and not {v for v in q if v<32}-F
    masks=set()
    for degree in range(3):
        for points in combinations(sorted(near),degree):
            keep=set(points);required=near-keep
            if not required<=outside or len(required)>K:continue
            # Once the new star edge is present, each old internal vertex
            # incident to it must lose one of its two old path edges.
            choices=[]
            for i in points:
                if i==0 or i+1==len(q) or {i-1,i+1}&required:continue
                choices.append(sorted({i-1,i+1}&outside-keep))
            for selected in product(*choices):
                have=required|set(selected)
                if len(have)>K:continue
                for extra in combinations(sorted(outside-keep-have),K-len(have)):
                    removed=tuple(sorted(have|set(extra)))
                    if degree==2 and not any(points[0]<i<points[1] for i in removed):continue
                    masks.add(removed)
    return masks

def runs(q,D):
    intervals=[];start=0
    for i in (*D,len(q)):
        if start<i:intervals.append((start,i-1))
        start=i+1
    return intervals

def rooted_relabellings(q):
    @lru_cache(maxsize=None)
    def charts(l,r):
        opts=[]
        for interval in (q[l:r+1],q[l:r+1][::-1]):
            axes={};word=bytes(axes.setdefault((a^b).bit_length()-1,len(axes)) for a,b in zip(interval,interval[1:]))
            other=set(range(9))-axes.keys()
            for order in permutations(sorted(other)):
                perm=axes|{a:len(axes)+j for j,a in enumerate(order)}
                def image(v):
                    return sum(((v>>a)&1)<<b for a,b in perm.items())
                bits=[1<<image(v^interval[0]) for v in q]
                whole=sum(bits)|(1<<image(9^interval[0]))
                opts.append((word,whole,bits))
        best=min(row[0] for row in opts)
        return best,[row[1:] for row in opts if row[0]==best]
    def key(l,r,D):
        word,opts=charts(l,r)
        return word,min(whole^sum(bits[i] for i in D) for whole,bits in opts)
    return key

def main(a):
    d=load(M/"310-recombining-missing-face-snakes/trade/mixed-16-1-0-16-r189-c150-cap3000-unmarked.json")
    parents=[r["vertices"] for r in d["entries"]];F=set(load(PREV/"high-seeds.json")["face_vertices"])
    count=[];cases=[];seen=set()
    with TemporaryDirectory() as raw:
        w=Path(raw);exe=w/"connect.exe";data=w/"inputs";out=w/"wins";s=w/"states"
        with data.open("w") as stream:
            for idx in range(a.start,min(a.stop,len(parents))):
                q=parents[idx]
                key_for=rooted_relabellings(q)
                D=allowed(q,F,a.k);count.append(len(D))
                for removed in sorted(D):
                    pieces_source=runs(q,removed);l,r=max(pieces_source,key=lambda t:t[1]-t[0])
                    key=key_for(l,r,removed)
                    if key in seen:continue
                    seen.add(key)
                    chains=[q[a:b+1] for a,b in pieces_source]
                    adjacent=[c for c in chains if any((t^9).bit_count()==1 for t in (c[0],c[-1]))]
                    middle=[9]
                    for j,c in enumerate(adjacent):
                        chains.remove(c)
                        towards=c if (c[-1]^9).bit_count()==1 else c[::-1]
                        middle=towards+middle if j==0 else middle+towards[::-1]
                    chains.append(middle)
                    first=next(c for c in chains if q[l] in c)
                    ordered=[first]+[c for c in chains if c is not first]
                    stream.write("|".join(",".join(map(str,c)) for c in ordered)+"\n")
                    cases.append((idx,removed,l,r,len(ordered)))
        del seen
        driver=w/"Join.cs"
        driver.write_text((PREV/"Join.cs").read_text().replace("File.ReadAllLines(args[0])","File.ReadLines(args[0])"))
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",driver],check=True)
        subprocess.run(list(map(str,[exe,data,9,a.cap,0,out,s,187])),check=True)
        rows=[list(map(int,line.split())) for line in s.read_text().splitlines()]
        examples=[]
        for line in out.read_text().splitlines():
            ix,mask,length,word=line.split();ix,mask,length=map(int,(ix,mask,length));q=list(map(int,word.split(",")))
            checked(q,9);assert len(q)==length+1;idx,D,l,r,ncomp=cases[ix]
            case=dict(parent=idx,removed=D,longest_interval=[l,r])
            full=mask==(1<<ncomp)-1
            assert full or length>=192
            if full:assert {v for i,v in enumerate(parents[idx]) if i not in D}<=set(q) and {v for v in q if v<32}==F
            e=dict(case=case,edges=length,vertices=q,whole_face=full)
            if length>=192:save(HERE.parent/"longer-snake.json",e)
            examples.append(e)
        tranche="" if (a.start,a.stop)==(0,16) else f"-donors{a.start}-{a.stop}"
        save(HERE/f"delete-{a.k}{tranche}-cap{a.cap}.json",dict(removed=a.k,donor_slice=[a.start,a.stop],source_file=str(d.get("stage","mixed-189")),
            source_order="mixed-16-1-0-16-r189-c150-cap3000-unmarked",valid_sets_by_donor=count,
            inequivalent_configurations=len(cases),processed=len(rows),capped=sum(r[2] for r in rows),states=sum(r[1] for r in rows),
            maximum=max((r[-1] for r in rows),default=-1),by_maximum=Counter(r[-1] for r in rows),examples=examples))
        print(a.k,count,len(cases),len(rows),sum(r[2] for r in rows),sum(r[1] for r in rows),max((r[-1] for r in rows),default=-1),flush=True)
if __name__=="__main__":
    p=ArgumentParser();p.add_argument("k",type=int);p.add_argument("--cap",type=int,default=1000000)
    p.add_argument("--start",type=int,default=0);p.add_argument("--stop",type=int,default=16)
    p.add_argument("--each",action="store_true")
    opts=p.parse_args()
    if opts.each:
        for i in range(opts.start,opts.stop):
            if (HERE/f"delete-{opts.k}-donors{i}-{i+1}-cap{opts.cap}.json").exists():continue
            opts.start=i;opts.stop=i+1;main(opts)
    else:main(opts)
