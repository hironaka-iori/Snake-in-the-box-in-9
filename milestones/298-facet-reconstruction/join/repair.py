"""Repair the near-record joined walks, including simultaneous changes at both chord sites."""
import argparse,json,subprocess,sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent.parent/"297-bridge-48"))
from patch_audit import valid,CSC


def word(q):
    axes={}
    return tuple(axes.setdefault(u^v,len(axes)) for u,v in zip(q,q[1:]))


def main(args):
    rows=json.loads((HERE/"extended-192-near3.json").read_bytes())["near"]
    seeds={}
    def add(q):
        pos={v:j for j,v in enumerate(q)}
        pairs=[(i,pos[y]) for i,v in enumerate(q) for b in range(9) if (y:=v^(1<<b)) in pos and pos[y]>i+1]
        inner=sum(i>0 and j<len(q)-1 for i,j in pairs)
        if args.inner and not inner:return
        if args.max_defects<len(pairs):return
        key=min(word(q),word(q[::-1]))
        if key not in seeds:seeds[key]=(len(pairs),-inner,q)
    for r in rows:
        q=r["path"]
        for n in range(193,len(q)+1):
            for i in range(len(q)-n+1):add(q[i:i+n])
    with TemporaryDirectory() as tmp:
        w=Path(tmp);exe=w/"repair.exe";src=w/"paths.txt"
        src.write_text("".join(" ".join(map(str,q))+"\n" for _,_,q in sorted(seeds.values())),encoding="ascii")
        subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(HERE/"repair.cs")],check=True)
        call=subprocess.run([str(exe),str(src),str(args.parents),str(args.fan),str(args.slack)],capture_output=True,text=True)
        if call.returncode:raise RuntimeError(call.stderr)
        report=dict(parameters=vars(args),source_shapes=len(seeds))
        for line in call.stdout.splitlines():
            key,vals=line.split(" ",1)
            if key=="stats":
                report["counts"]=dict(zip(["seeds","searched","translations","within_budget","rotations","duplicates_sampled","visited_or_sampled","queued"],map(int,vals.split())))
            elif key=="PATH":
                q=list(map(int,vals.split(",")));valid(q,9);assert len(q)>=193
                report.update(path=q,length=len(q)-1)
        assert "counts" in report
        (HERE/(args.out+".json")).write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")
        print(report["counts"],report.get("length"),flush=True)


if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("--parents",type=int,default=350);a.add_argument("--fan",type=int,default=5)
    a.add_argument("--slack",type=int,default=0);a.add_argument("--max-defects",type=int,default=1)
    a.add_argument("--inner",action="store_true");a.add_argument("--out",default="repairs");main(a.parse_args())
