"""Join arms from the sixteen partial-face donors under independent face symmetries."""
import argparse,subprocess,sys
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from repair import HERE,M,PREV
from scan import CSC,donors,load,save
from witness import checked
from high_seeds import key

P310=M/"310-recombining-missing-face-snakes/transplant"
sys.path.insert(0,str(P310))
from cross import symmetries

def main(a):
    source=load(M/"310-recombining-missing-face-snakes/trade/mixed-16-1-0-16-r189-c150-cap3000-unmarked.json")
    F=load(PREV/"high-seeds.json")["face_vertices"]
    parents=[r["vertices"] for r in source["entries"]]
    if a.mixed:
        parents.extend(r["vertices"] for r in load(HERE/"four-omissions.json")["marked_path_by_donor"])
    maps=[[d^sum(((v>>j)&1)<<b for j,b in enumerate(pi)) for v in range(512)] for pi,d in symmetries(F)]
    known={190:set(map(key,donors("near190")[1])),191:set(map(key,donors("records")[1]))}
    allface=set(F)
    with TemporaryDirectory() as raw:
        w=Path(raw);exe=w/"join.exe";driver=w/"Cross.cs";p=w/"parents";g=w/"maps";f=w/"face";out=w/"hits";s=w/"counts"
        for path,rows in ((p,parents),(g,maps)):
            path.write_text("\n".join(",".join(map(str,row)) for row in rows))
        f.write_text(",".join(map(str,F)))
        src=(P310/"Cross.cs").read_text().replace("==65535 || len>=192","==65535 || len>=190")
        driver.write_text(src)
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",driver],check=True)
        subprocess.run(list(map(str,[exe,p,g,f,a.connector-1,a.minimum,out,s,a.arm])),check=True)
        counts=list(map(int,s.read_text().split()));assert counts[-1] or counts[0]==4*96*len(parents)**2
        marked=Counter();catalogued=Counter();novel=Counter();examples=[]
        for line in out.read_text().splitlines():
            *ids,vs=line.split();length,i,lr,cut,j,rr,k,start,depth,has=map(int,ids)
            q=list(map(int,vs.split(",")));checked(q,9)
            assert length==len(q)-1 and bool(has)==(allface<=set(q))
            left=parents[i][::-1] if lr else parents[i];right=parents[j][::-1] if rr else parents[j]
            assert q[:cut+1]==left[:cut+1] and q[cut+1+depth:]==[maps[k][v] for v in right[start:]]
            new=length>=190 and key(q) not in known.get(length,set())
            if has:marked[length]+=1
            if length in known and not new:catalogued[length]+=1
            if new:novel[length]+=1
            if has or new:
                e=dict(edges=length,vertices=q,whole_face=bool(has),new_above_189=new,
                       left=[i,lr,cut],right=[j,rr,start],symmetry=k,connector_edges=depth+1)
                examples.append(e)
                if length>=192:save(HERE.parent/"longer-snake.json",e)
        name=f"exchange-{'mixed' if a.mixed else 'partial'}-bridge{a.connector}-arm{a.arm}-min{a.minimum}"
        save(HERE/(name+".json"),dict(parent_count=len(parents),connector=[1,a.connector],minimum_arm=a.arm,
            minimum_hit=a.minimum,counts=counts,marked=marked,catalogued=catalogued,novel=novel,examples=examples))
        print(name,counts,marked,catalogued,novel,flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("connector",type=int);p.add_argument("--arm",type=int,default=40)
    p.add_argument("--minimum",type=int,default=185);p.add_argument("--mixed",action="store_true")
    main(p.parse_args())
