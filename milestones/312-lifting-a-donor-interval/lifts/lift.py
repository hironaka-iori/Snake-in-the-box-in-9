"""Lift every interval and repair at most one chronological vertex."""
import argparse,subprocess,sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent;M=HERE.parents[1]
sys.path.insert(0,str(M/"309-rebuilding-the-missing-face/transplant"))
from scan import CSC,donors,load,save
from witness import checked
from high_seeds import key

def inputs(bank):
    if bank=="marked187":
        d=load(M/"311-changing-a-parity-class/transplant/four-omissions.json")
        return 9,[r["vertices"] for r in d["marked_path_by_donor"]]
    if bank=="eight96":
        return 8,[r["path"] for r in load(M/"248-rooted-arm-capacity/parents.json")["rows"] if r["edges"]==96]
    if bank=="record-windows":
        n,records=donors("records")
        return n,[w for p in records for w in (p[:-1],p[1:])]
    return donors(bank)

def main(a):
    dim,bank=inputs(a.bank);end=min(a.stop,len(bank));src=bank[a.start:end];parent_count=len(bank)
    prefix=f"{a.bank}-{a.start}-{end}"+("-two" if a.changes==2 else "")+("-all" if a.occurrences else "")
    controls=None
    if a.bank=="marked187":
        d=load(M/"310-recombining-missing-face-snakes/trade/mixed-16-1-0-16-r189-c150-cap3000-unmarked.json")
        controls=[key(r["vertices"]) for r in d["entries"]]
    with TemporaryDirectory() as raw:
        w=Path(raw);exe=w/"lifts.exe";p=w/"donors";out=w/"wins";s=w/"counts"
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",HERE/"Lifts.cs",HERE/"Two.cs"],check=True)
        p.write_text("\n".join(",".join(map(str,q)) for q in src))
        subprocess.run(list(map(str,[exe,p,dim,int(not a.exhaust),out,s,a.changes,int(a.occurrences)])),check=True)
        found=[];returned_control=set()
        for line in out.read_text().splitlines():
            j,b,l,r,edit,c,vs=line.split();j,b,l,r,c=map(int,(j,b,l,r,c))
            edits=sorted(v for v in map(int,edit.split(",")) if v>=0)
            orig=src[j];q=list(map(int,vs.split(",")));native=orig[:l+1]+[v^b for v in orig[l:r+1]]+orig[r:]
            assert len(q)==len(orig)+2 and sum((v^u)==b for v,u in zip(orig[l:r],orig[l+1:r+1]))==c
            diffs=[i for i,(x,y) in enumerate(zip(q,native)) if x!=y]
            assert diffs==edits;checked(q,dim)
            rec=dict(source=j+a.start,bit=b,interval=[l,r],edits=edits,crossings=c,edges=len(q)-1,vertices=q)
            if controls is not None and key(q)==controls[j+a.start]:returned_control.add(j+a.start)
            found.append(rec)
            if len(q)-1>=192:save(HERE.parent/"longer-snake.json",rec)
        labels=("source","intervals","no_crossing","already_induced","star" if a.changes==1 else "coverable",
                "repair_centres" if a.changes==1 else "repair_trials","valid_moves","valid_uncrossed")
        rows=[dict(zip(labels,map(int,line.split()))) for line in s.read_text().splitlines()]
        for row in rows:row["source"]+=a.start
        assert len(rows)==len(src) or found and found[-1]["edges"]>=192
        for r,q in zip(rows,src):
            assert r["intervals"]==dim*len(q)*(len(q)+1)//2 or found and found[-1]["edges"]>=192
        save(HERE/(prefix+".json"),dict(bank=a.bank,changes=a.changes,donor_count=parent_count,range=[a.start,end],rows=rows,
            returned_control=sorted(returned_control),examples=found))
        print(a.bank,a.start,end,len(rows),sum(r["intervals"] for r in rows),sum(r[labels[4]] for r in rows),
            sum(r["valid_moves"] for r in rows),len(found),len(returned_control),flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("bank");p.add_argument("start",type=int);p.add_argument("stop",type=int)
    p.add_argument("--exhaust",action="store_true");p.add_argument("--occurrences",action="store_true")
    p.add_argument("--changes",type=int,choices=(1,2),default=1);main(p.parse_args())
