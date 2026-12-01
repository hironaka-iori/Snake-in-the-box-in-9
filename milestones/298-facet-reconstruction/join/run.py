"""Join two independent facet forests at every possible common set of crossings."""
import argparse,json,subprocess,sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
PREV=HERE.parent.parent/"297-bridge-48"
sys.path.insert(0,str(PREV))
from patch_audit import bank,valid,CSC
from face_audit import face_points


def main(args):
    group=args.group
    records={}
    if group in ("extended","perturbed"):
        data=json.loads((HERE/"extended.json").read_bytes());d=9
        if group=="perturbed":
            data+=json.loads((HERE/"perturbed.json").read_bytes())["new_classes"]
        for i,r in enumerate(data):records[i]=r["points"]
    else:
        inputs=bank(group)
        catalogue=json.loads((PREV/f"faces-{group}.json").read_bytes())
        for i,c in enumerate(catalogue):
            name,a,s=c[0];d,p=inputs[name]
            records[i]=sorted(face_points((d,p,[]),a,s))
    minimum=args.target or (98 if group=="controls" else 192)
    stop=args.stop or minimum
    result=dict(group=group,dimension=d,shapes=len(records),target=minimum,partitions=[])
    with TemporaryDirectory() as tmp:
        w=Path(tmp);exe=w/"join.exe";src=w/"inputs.txt"
        src.write_text("".join(" ".join(map(str,[i,*q]))+"\n" for i,q in records.items()),encoding="ascii")
        subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(HERE/"forest_join.cs")],check=True)
        threshold=8278 if group=="perturbed" else 0
        with subprocess.Popen([str(exe),str(src),str(d-1),str(minimum),str(stop),str(args.near),"census" if args.census else "best",str(threshold)],stdout=subprocess.PIPE,text=True) as proc:
            for line in proc.stdout:
                fields=line.split()
                if fields[0] in ["PATH","NEAR"]:
                    bad=int(fields.pop(1)) if fields[0]=="NEAR" else 0
                    l,r,code,shift=map(int,fields[1:5]);q=list(map(int,fields[5].split(",")))
                    assert len(q)>minimum
                    perm=[(code>>(3*(d-2-j)))&7 for j in range(d-1)]
                    assert sorted(perm)==list(range(d-1))
                    image={shift^sum(((v>>j)&1)<<b for j,b in enumerate(perm)) for v in records[l]}
                    assert set(q)==image|{v+(1<<(d-1)) for v in records[r]}
                    if fields[0]=="NEAR":
                        positions={v:j for j,v in enumerate(q)}
                        assert len(q)==len(positions) and all((u^v).bit_count()==1 for u,v in zip(q,q[1:]))
                        chords=[(j,positions[u]) for j,v in enumerate(q) for a in range(d) if
                                (u:=v^(1<<a)) in positions and j+1<positions[u]]
                        assert len(chords)==bad
                        result.setdefault("near",[]).append(dict(first=l,second=r,axes=perm,shift=shift,path=q,chords=chords))
                        continue
                    valid(q,d)
                    result["witness"]=dict(length=len(q)-1,path=q,first=l,second=r,axes=perm,shift=shift)
                    if args.census:result.setdefault("distinct_snakes",[]).append(result["witness"])
                    else:print("witness",l,r,len(q)-1,flush=True)
                elif fields[0]=="PART":
                    result["partitions"].append(list(map(int,fields[1:])));print(line.strip(),flush=True)
                elif fields[0]=="COUNTS":
                    result["extra_contacts"]={i:n for i,n in enumerate(map(int,fields[1].split(","))) if n}
                    result["connected_chains_within_limit"]={i:n for i,n in enumerate(map(int,fields[2].split(","))) if n}
                else:
                    assert fields[0] in ("DONE","STOP")
                    result["complete"]=fields[0]=="DONE"
                    result["best_above_requested_threshold"]=int(fields[1]) or None
            if proc.wait() or "complete" not in result:raise RuntimeError("Search unfinished")
    suffix="" if args.near<0 else "-near"+str(args.near)
    if args.census:suffix+="-census"
    (HERE/f"{group}-{minimum}{suffix}.json").write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf8")


if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("group",choices=["archive","controls","extended","perturbed"])
    a.add_argument("--near",type=int,default=-1)
    a.add_argument("--census",action="store_true")
    a.add_argument("--target",type=int);a.add_argument("--stop",type=int);main(a.parse_args())
