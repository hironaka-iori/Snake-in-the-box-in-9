"""Join two independent facet forests at every possible common set of crossings."""
import argparse,csv,io,json,subprocess,sys
from zipfile import ZipFile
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
    if group in ("extended","perturbed","offspring","descent"):
        data=json.loads((HERE/"extended.json").read_bytes());d=9
        if group=="perturbed":
            data+=json.loads((HERE/"perturbed.json").read_bytes())["new_classes"]
        if group=="offspring":
            data+=json.loads((HERE/"offspring.json").read_bytes())["new_classes"]
        if group=="descent":
            data+=json.loads((HERE/"descent.json").read_bytes())["new_classes"]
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
    if group in ("offspring","descent") and len(records)==8278:
        result.update(complete=True,new_shapes=0,eligible_shape_pairs=0)
        suffix="" if args.near<0 else "-near"+str(args.near)
        (HERE/f"{group}-{minimum}{suffix}.json").write_text(json.dumps(result)+"\n",encoding="utf8")
        print("No new facet shapes in this parent selection",flush=True)
        return
    with TemporaryDirectory() as tmp:
        w=Path(tmp);exe=w/"join.exe";src=w/"inputs.txt"
        src.write_text("".join(" ".join(map(str,[i,*q]))+"\n" for i,q in records.items()),encoding="ascii")
        subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(HERE/"forest_join.cs")],check=True)
        threshold=8278 if group in ("perturbed","offspring","descent") else 0
        cmd=[str(exe),str(src),str(d-1),str(minimum),str(stop),str(args.near),"census" if args.census else "best",str(threshold)]
        if args.harvest:
            assert minimum in (189,190) and group=="extended"
            with ZipFile(PREV.parents[1]/"work/record_snakes.csv.zip") as z:raw=z.read("snakes_dim9_190.csv")
            paths=[list(map(int,r["vertices"].split())) for r in csv.DictReader(io.StringIO(raw.decode("utf8")))]
            paths.extend(q for _,q in bank("archive").values())
            def word(q):
                keys={}
                return "".join(str(keys.setdefault(u^v,len(keys))) for u,v in zip(q,q[1:]))
            known={min(word(q),word(q[::-1])) for q in paths}
            assert len(known)==1173
            knownfile=w/"known.txt";knownfile.write_text("\n".join(sorted(known))+"\n",encoding="ascii")
            cmd.extend([str(args.harvest),str(knownfile)])
        if args.start or args.count is not None:
            if not args.harvest:cmd.extend(["0","-"])
            finish=min(len(records),args.start+args.count) if args.count is not None else len(records)
            cmd.extend([str(args.start),str(finish)])
            result.update(first=args.start,last_exclusive=finish)
        with subprocess.Popen(cmd,stdout=subprocess.PIPE,text=True) as proc:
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
                    if args.harvest:
                        assert min(word(q),word(q[::-1])) not in known
                        result.setdefault("distinct_snakes",[]).append(result["witness"])
                    elif args.census:result.setdefault("distinct_snakes",[]).append(result["witness"])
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
    if args.harvest:suffix+="-harvest"+str(args.harvest)
    if args.start or args.count is not None:suffix+="-"+str(args.start)+"-"+str(finish)
    (HERE/f"{group}-{minimum}{suffix}.json").write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf8")


if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("group",choices=["archive","controls","extended","perturbed","offspring","descent"])
    a.add_argument("--near",type=int,default=-1)
    a.add_argument("--census",action="store_true")
    a.add_argument("--harvest",type=int,default=0)
    a.add_argument("--start",type=int,default=0);a.add_argument("--count",type=int)
    a.add_argument("--target",type=int);a.add_argument("--stop",type=int);main(a.parse_args())
