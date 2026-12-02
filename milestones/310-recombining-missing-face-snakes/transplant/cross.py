"""Recombine two high face-containing parents using the full face stabiliser."""
import argparse,subprocess
from collections import Counter
from itertools import permutations
from tempfile import TemporaryDirectory
from batch import HERE,PREV
from scan import CSC,load,save
from witness import canonical_frame,checked
from high_seeds import key

def symmetries(F):
    perms=[];target=set(F)
    for inner in permutations(range(5)):
        images=[sum(1<<b for j,b in enumerate(inner) if v>>j&1) for v in F]
        for d in range(32):
            if {v^d for v in images}!=target:continue
            for outer in permutations(range(5,9)):perms.append((inner+outer,d))
    assert len(perms)==96
    return perms

def main(a):
    initial=load(PREV/"high-seeds.json");F=initial["face_vertices"];parents=[];origins=[];initialkeys=set()
    def add(q,src):
        k=key(q)
        if k in initialkeys or len(q)-1<a.minimum_parent:return
        checked(q,9);assert {v for v in q if v<32}==set(F)
        parents.append(q);origins.append(src);initialkeys.add(k)
    for k,r in enumerate(initial["seeds"]):add(r["vertices"],["309/high-seeds",k])
    for src in a.inputs:
        p=HERE/(src+".json")
        if not p.exists():p=PREV/(src+".json")
        d=load(p)
        for k,r in enumerate(d["examples"]):
            q=r["vertices"]
            if len(q)-1<a.minimum_parent or key(q) in initialkeys or not r.get("whole_face",True):continue
            if "source" in r:q=canonical_frame(q,r["source"],9)[0]
            add(q,[src,k])
            if len(parents)>=a.limit:break
        if len(parents)>=a.limit:break
    parents=parents[:a.limit];origins=origins[:a.limit];initialkeys=set(map(key,parents))
    if a.trim:
        parents=[q[a.trim:len(q)-a.trim] for q in parents]
    transforms=symmetries(F);maps=[]
    for pi,d in transforms:
        maps.append([d^sum(1<<b for j,b in enumerate(pi) if v>>j&1) for v in range(512)])
    from pathlib import Path
    with TemporaryDirectory() as tmp:
        w=Path(tmp);exe=w/"cross.exe";src=w/"q";g=w/"g";face=w/"f";hit=w/"out";cnt=w/"counts"
        for f,rows in ((src,parents),(g,maps)):f.write_text("\n".join(",".join(map(str,q)) for q in rows))
        face.write_text(",".join(map(str,F)))
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",HERE/"Cross.cs"],check=True)
        subprocess.run(list(map(str,[exe,src,g,face,a.connector-1,a.minimum_hit,hit,cnt,a.min_arm])),check=True)
        counts=list(map(int,cnt.read_text().split()));examples=[];levels=Counter();after=Counter()
        native_rows=hit.read_text().splitlines();tail_counts=None
        if a.grow and not counts[-1]:
            cores=w/"cores";ext=w/"grow.exe";wins=w/"wins";stat=w/"s"
            cores.write_text("\n".join(line.split()[-1] for line in native_rows))
            subprocess.run([CSC,"/nologo","/optimize+",f"/out:{ext}",PREV/"Join.cs"],check=True)
            subprocess.run(list(map(str,[ext,cores,9,a.grow_cap,a.grow-1,wins,stat,a.grow])),check=True)
            rows=[list(map(int,row.split())) for row in stat.read_text().splitlines()]
            tail_counts=dict(cores_searched=len(rows),states=sum(row[1] for row in rows),capped=sum(row[2] for row in rows))
            for line in wins.read_text().splitlines():
                ix,_,length,seq=line.split();ix,length=int(ix),int(length);q=list(map(int,seq.split(",")))
                checked(q,9);assert set(F)<=set(q) and len(q)-1==length
                raw=native_rows[ix].split();core=list(map(int,raw[-1].split(",")))
                assert any(core==q[i:i+len(core)] or core[::-1]==q[i:i+len(core)] for i in range(len(q)-len(core)+1))
                levels[length]+=1
                if key(q) not in initialkeys:
                    after[length]+=1;row=dict(edges=length,vertices=q,whole_face=True,core_source=list(map(int,raw[:-1])),core_vertices=core)
                    examples.append(row)
                    if length>=192:save(HERE.parent/"longer-snake.json",row)
            native_rows=[]
        for line in native_rows:
            *fields,raw=line.split();length,i,lr,cut,j,rr,s,offset,depth,has=map(int,fields);q=list(map(int,raw.split(",")))
            checked(q,9);assert length==len(q)-1 and bool(has)==(set(F)<=set(q))
            left=parents[i][::-1] if lr else parents[i];right=parents[j][::-1] if rr else parents[j]
            assert q[:cut+1]==left[:cut+1] and q[cut+1+depth:]==[maps[s][v] for v in right[offset:]]
            levels[length]+=1
            if key(q) not in initialkeys:
                after[length]+=1
                row=dict(edges=length,vertices=q,whole_face=bool(has),left=[i,lr,cut],right=[j,rr,offset],
                        symmetry=s,connector_edges=depth+1)
                examples.append(row)
                if length>=192:save(HERE.parent/"longer-snake.json",row)
        assert counts[-1] or counts[0]==4*96*len(parents)**2
        save(HERE/(a.name+".json"),dict(dimension=9,target_face=F,parents=origins,minimum_parent=a.minimum_parent,
            connector_range=[1,a.connector],minimum_arm=a.min_arm,minimum_hit=a.minimum_hit,trimmed_each_end=a.trim,
            regrowth_minimum=a.grow,tail_search=tail_counts,counts=dict(zip(("oriented_placements","partial_connectors","direct_joins","length_qualified",
              "occurrences","distinct","maximum","target_reached"),counts)),by_length=levels,new_by_length=after,examples=examples))
        print(len(parents),counts,levels,after,flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("name");p.add_argument("minimum_parent",type=int);p.add_argument("connector",type=int)
    p.add_argument("minimum_hit",type=int);p.add_argument("inputs",nargs="*");p.add_argument("--limit",type=int,default=100);p.add_argument("--min-arm",type=int,default=0)
    p.add_argument("--trim",type=int,default=0);p.add_argument("--grow",type=int,default=0);p.add_argument("--grow-cap",type=int,default=250000)
    main(p.parse_args())
