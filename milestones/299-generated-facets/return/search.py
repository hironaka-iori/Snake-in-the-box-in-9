"""Join a newly observed facet to an archived or newly observed partner."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PREVIOUS = ROOT / "milestones/298-facet-reconstruction"
CSC = Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")


def normal(path):
    transitions = [u ^ v for u, v in zip(path, path[1:])]
    def label(sequence):
        labels = {}
        return "".join(str(labels.setdefault(t, len(labels))) for t in sequence)
    return min(label(transitions), label(reversed(transitions)))


def archive_words():
    original = [r["vertex_sequence"] for r in json.loads((ROOT/"work/bank9.json").read_bytes())]
    with ZipFile(ROOT/"work/record_snakes.csv.zip") as z:
        data = z.read("snakes_dim9_190.csv").decode("utf8")
    original.extend(list(map(int,r["vertices"].split())) for r in csv.DictReader(StringIO(data)))
    words = {normal(p) for p in original}
    assert len(words) == len(original) == 1173
    return words


def check(path, low, high):
    assert set(path) == set(low) | {v+256 for v in high}
    assert len(path) == len(set(path)) and all(0 <= v < 512 for v in path)
    for j, v in enumerate(path):
        if j:
            assert (v ^ path[j-1]).bit_count() == 1
        assert all((v ^ path[i]).bit_count() >= 2 for i in range(j-1))


def transform(vertices, permutation, translation):
    assert sorted(permutation) == list(range(8)) and 0 <= translation < 256
    return {translation ^ sum(1 << a for i,a in enumerate(permutation) if (v >> i) & 1) for v in vertices}


def primary(forests, first_new, target, start, end, work):
    inp, exe = work/"points", work/"join.exe"
    inp.write_text("".join(" ".join(map(str,[i,*r["points"]]))+"\n" for i,r in enumerate(forests)),encoding="ascii")
    source = PREVIOUS/"join/forest_join.cs"
    subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(source)],check=True)
    # Retain one representative of every realised path shape, with no cutoff below 192.
    cmd=[str(exe),str(inp),"8",str(target),"192","-1","census",str(first_new),"0","-",str(start),str(end)]
    partitions, found = [], []
    complete = None
    with subprocess.Popen(cmd,stdout=subprocess.PIPE,text=True,encoding="ascii") as proc:
        for line in proc.stdout:
            a=line.split()
            if a[0]=="PART":
                partitions.append(list(map(int,a[1:])))
                print(line.strip(),flush=True)
            elif a[0]=="PATH":
                i,j,code,delta=map(int,a[1:5]); q=list(map(int,a[5].split(",")))
                perm=[(code >> (3*(7-b))) & 7 for b in range(8)]
                assert max(i,j)>=first_new
                check(q,transform(forests[i]["points"],perm,delta),forests[j]["points"])
                found.append(dict(first=i,second=j,axes=perm,xor=delta,path=q,edges=len(q)-1))
            else:
                assert a[0] in ("DONE","STOP")
                complete = a[0]=="DONE"
        if proc.wait()!=0 or complete is None:
            raise RuntimeError("Primary enumeration incomplete")
    totals=partitions[-1] if partitions else [None]*6
    return dict(complete=complete,cumulative_partitions=partitions,matched_footprints=totals[3],
                exact_contacts=totals[4],solutions=totals[5],witnesses=found)


def independent(forests, first_new, target, start, end, work):
    inp, exe, output=work/"points",work/"footprints.exe",work/"verified"
    inp.write_text("".join(",".join(map(str,r["points"]))+"\n" for r in forests),encoding="ascii")
    # The published verifier has no pair filter. Restrict only its comparison loop
    # so that at least one of its independently represented patterns is new.
    source=(PREVIOUS/"join_audit/Footprints.cs").read_text(encoding="utf8")
    marker="if(sameHeight && target.F.Id>source.F.Id) continue;"
    assert source.count(marker)==1
    changed=source.replace(marker,marker+f"\n            if(target.F.Id<{first_new} && source.F.Id<{first_new}) continue;")
    generated=work/"ReturnFootprints.cs";generated.write_text(changed,encoding="utf8")
    subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(generated)],check=True)
    subprocess.run([str(exe),str(inp),str(target),str(output),str(start),str(end-start),"census"],check=True)
    rows=[json.loads(line) for line in output.read_bytes().splitlines()]
    summary=rows.pop()
    assert (summary["first"],summary["last_exclusive"],summary["threshold"])==(start,end,target)
    assert sum(r["count"] for r in rows)==summary["solutions"]
    for r in rows:
        q=r["path"]; a,b=r["from"],r["to"]
        assert max(a,b)>=first_new and normal(q)==r["normal_word"]
        check(q,forests[b]["points"],transform(forests[a]["points"],r["axes"],r["xor"]))
        r["edges"]=len(q)-1
    return dict(complete=True,**summary,witnesses=rows)


def main(args):
    old_file=PREVIOUS/"join/extended.json"
    old_bytes=old_file.read_bytes()
    new_bytes=args.new.read_bytes()
    old_digest=sha256(old_bytes).hexdigest()
    new_digest=sha256(new_bytes).hexdigest()
    old=json.loads(old_bytes)
    supplied=json.loads(new_bytes)
    extras=supplied["new_classes"] if isinstance(supplied,dict) else supplied
    assert len(old)==8278 and extras
    all_shapes=old+extras
    first_new=len(old) if args.first_new is None else args.first_new
    assert len(old)<=first_new<len(all_shapes)
    earlier_sources={}
    if first_new>len(old):
        first_file=HERE.parent/"new.json"
        first_bytes=first_file.read_bytes()
        first_facets=json.loads(first_bytes)
        prefix_size=min(len(first_facets),first_new-len(old))
        assert [r["points"] for r in first_facets[:prefix_size]]==[r["points"] for r in extras[:prefix_size]]
        earlier_sources[first_file.name]=sha256(first_bytes).hexdigest()
    start=args.start
    end=len(all_shapes) if args.count is None else min(start+args.count,len(all_shapes))
    assert 0<=start<end<=len(all_shapes)
    known=archive_words()
    with TemporaryDirectory() as tmp:
        engine = primary if args.engine=="primary" else independent
        result=engine(all_shapes,first_new,args.target,start,end,Path(tmp))
    words=[normal(r["path"]) for r in result["witnesses"]]
    assert len(words)==len(set(words)) and not known.intersection(words)
    assert all(r["edges"]>=args.target for r in result["witnesses"])
    result.update(original_classes=len(old),generated_classes=len(extras),target=args.target,
                  first=start,last_exclusive=end,original_sha256=old_digest,
                  generated_sha256=new_digest,prior_generated_sources=earlier_sources,
                  first_new=first_new,new_classes_considered=len(all_shapes)-first_new,
                  catalogue_classes=len(all_shapes),
                  shape_count_by_length=Counter(r["edges"] for r in result["witnesses"]))
    name=f"{args.label}-{old_digest[:12]}-{new_digest[:16]}-{args.target}-{args.engine}"
    if first_new!=len(old):
        name+=f"-from{first_new}"
    if start or end!=len(all_shapes):
        name+=f"-{start}-{end}"
    out=HERE/(name+".json")
    pending=out.with_suffix(".pending")
    pending.write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf8")
    pending.replace(out)
    print(name,"complete",result["complete"],"maps",result["matched_footprints"],
          "exact contacts",result["exact_contacts"],"paths",result["solutions"],
          "distinct",dict(result["shape_count_by_length"]),flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("engine",choices=("primary","independent"))
    ap.add_argument("--target",type=int,choices=(190,191,192),default=190)
    ap.add_argument("--new",type=Path,default=HERE.parent/"new.json")
    ap.add_argument("--label",default="return")
    ap.add_argument("--first-new",type=int)
    ap.add_argument("--start",type=int,default=0)
    ap.add_argument("--count",type=int)
    main(ap.parse_args())
