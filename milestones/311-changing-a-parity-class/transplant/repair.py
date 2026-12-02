"""Restore all sixteen marked vertices while retaining both sides of a gap in a 189-edge near miss."""
from argparse import ArgumentParser,Namespace
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,sys,shutil
HERE=Path(__file__).resolve().parent;M=HERE.parents[1]
PREV=M/"309-rebuilding-the-missing-face/transplant"
sys.path.insert(0,str(PREV))
import join
from scan import CSC,load,save
from witness import checked

def main(a):
    F=load(PREV/"high-seeds.json")["face_vertices"]
    src=M/"310-recombining-missing-face-snakes/trade/mixed-16-1-0-16-r189-c150-cap3000-unmarked.json"
    parents=[r["vertices"] for r in load(src)["entries"]]
    order=[1583,2051,1580,2049,985,1929,987,1931,3613,3611,2908,2906,2907,2909,252,254]
    assert len(order)==len(parents)==16
    for p in parents:
        checked(p,9);assert set(F)-set(p)=={9}
    name=f"gaps-{a.low}-{a.high}-trim{a.trim}-cap{a.cap}";mask=sum(1<<x for x in F)
    with TemporaryDirectory() as raw:
        w=Path(raw)/"calc";w.mkdir();exe=w/"gaps.exe";data=w/"p";f=w/"F";out=w/"hits"
        shutil.copyfile(PREV/"Join.cs",w/"Join.cs")
        data.write_text("\n".join(",".join(map(str,q)) for q in parents));f.write_text(",".join(map(str,F)))
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",HERE/"Gaps.cs"],check=True)
        subprocess.run(list(map(str,[exe,data,f,a.low,a.high,a.trim,a.min_arm,out])),check=True)
        seed={}
        for line in out.read_text().splitlines():
            i,lo,hi,l,r,k,count=map(int,line.split());parts=sorted([[lo,l-1],[r+1,hi]],key=lambda z:z[0]-z[1])
            # The longer retained interval fixes the coordinate frame in the symmetry comparison.
            seed[i,lo,hi,l,r]=dict(source=i,archive_189=order[i],interval=parts[0],extra=parts[1],gap=[l,r],outer=[lo,hi],
                axes=31,fixed=0,mask=mask,components=k,occupancy=count)
        save(w/"configurations.json",dict(bank="labelled189",cases=list(seed.values())))
        join.HERE=w;join.donors=lambda name:(9,parents)
        join.main(Namespace(bank="labelled189",name=name,inputs=["configurations.json"],take=a.take,cap=a.cap,harvest=a.harvest))
        report=load(w/(name+".json"));report.update(source_catalogue=order,valid_gap_placements=len(seed),
            minimum_deleted_vertices=a.low,maximum_deleted_vertices=a.high,tip_trimming=a.trim,minimum_arm=a.min_arm)
        save(HERE/(name+".json"),report)
        if (w.parent/"longer-snake.json").exists():shutil.copyfile(w.parent/"longer-snake.json",HERE.parent/"longer-snake.json")
if __name__=="__main__":
    p=ArgumentParser();p.add_argument("low",type=int);p.add_argument("high",type=int);p.add_argument("trim",type=int);p.add_argument("cap",type=int)
    p.add_argument("--min-arm",type=int,default=8);p.add_argument("--take",type=int,default=0);p.add_argument("--harvest",type=int,default=187)
    main(p.parse_args())
