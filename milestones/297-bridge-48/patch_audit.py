"""Check full outside-face occupancies, labelled coverage and native branch certificates."""
import argparse
import base64
from collections import Counter
from hashlib import sha256
from itertools import combinations,product
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent.parent
CSC=Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")
ARCHIVE_HASH="0b973ddcd371680ad4efe07c01008c29437280514926daf1a67d99b6ba510edb"


def read(path):
    return json.loads(path.read_bytes())


def valid(path,d):
    assert path and len(path)==len(set(path)) and all(0<=v<1<<d for v in path)
    for j,v in enumerate(path):
        assert j==0 or (v^path[j-1]).bit_count()==1
        assert all((v^path[i]).bit_count()>=2 for i in range(j-1))


def bank(group):
    if group=="archive":
        file=ROOT/"work/bank9.json"
        assert sha256(file.read_bytes()).hexdigest()==ARCHIVE_HASH
        paths={f"191-{i}":(9,row["vertex_sequence"]) for i,row in enumerate(read(file))}
        assert len(paths)==131 and all(len(p)==192 for _,p in paths.values())
    else:
        source=HERE.parent/"248-rooted-arm-capacity/parents.json"
        paths={f"q8-{row['donor_index']}":(8,row["path"]) for row in read(source)["rows"]
               if row["edges"]==96}
        carlson=read(HERE.parent/"276-partners-of-optimal-arms/input-arms.json")["published"]["Carlson"]
        paths["q8-98"]=(8,carlson["geometric_vertices"])
        assert len(paths)==12
    for dim,path in paths.values():valid(path,dim)
    return paths


def earlier(group,target):
    catalog=HERE/f"faces-{group}.json"
    ledger=HERE/f"face-{group}.jsonl"
    if not (catalog.exists() and ledger.exists()):return set()
    cases=read(catalog)
    found=set()
    with ledger.open("rb") as f:
        for line in f:
            row=json.loads(line)
            if row["target"]>target or row["status"] not in ("excluded","capacity"):continue
            index=int(row["id"].split("-")[0])
            found.update(map(tuple,cases[index]))
    return found


def main(args):
    all_paths=bank(args.group)
    names=list(all_paths)[args.start:None if args.count is None else args.start+args.count]
    assert names
    name_indices={name:i for i,name in enumerate(names)}
    c=args.codim
    target=args.target if args.target is not None else (192 if args.group=="archive" else 98)
    expected={(name,axes,face) for name in names for axes in combinations(range(all_paths[name][0]),c)
              for face in range(1<<c)}
    ledger=HERE/f"patches-{args.group}-c{c}.jsonl"
    latest={}
    ids={}
    digest=sha256()
    byte_limit=ledger.stat().st_size
    length=0
    with ledger.open("rb") as f:
        while length<byte_limit:
            offset=f.tell()
            line=f.readline(byte_limit-offset)
            if not line.endswith(b"\n"):break
            digest.update(line)
            length=f.tell()
            r=json.loads(line)
            if r["donor"] not in name_indices or r["target"]!=target:continue
            key=(r["donor"],tuple(r["axes"]),r["face"])
            name,axes,face=key
            assert key in expected and r["dim"]==all_paths[name][0]
            assert r["id"]==f"{name}-{'_'.join(map(str,axes))}-{face}-{target}"
            assert r["status"] in {"excluded","open","witness"} and r["nodes"]>0
            if key in ids:
                assert ids[key]==r["id"]
                if latest[key][1]!="open":
                    assert latest[key][1]==r["status"]
            ids[key]=r["id"]
            latest[key]=(offset,r["status"])
    covered_faces=earlier(args.group,target)
    overlaps=Counter()
    counts=Counter()
    source=HERE/"patch_audit.cs"
    witnesses=[]
    with TemporaryDirectory(prefix="snake297-patch-audit-") as temp:
        tmp=Path(temp)
        data=tmp/"sources.txt"
        data.write_text("\n".join(" ".join(map(str,all_paths[name][1])) for name in names)+"\n",encoding="ascii")
        tree_file=tmp/"trees.txt"
        nodes=0
        with ledger.open("rb") as f,tree_file.open("w",encoding="ascii") as out:
            for key in sorted(expected):
                name,axes,face=key
                # The complement of the patch contains each opposite coordinate half.
                independent_halves=sum((name,axis,1-((face>>j)&1)) in covered_faces
                                       for j,axis in enumerate(axes))
                if key not in latest:
                    overlaps["missing",independent_halves]+=1
                    continue
                f.seek(latest[key][0]);r=json.loads(f.readline())
                stat=r["status"];counts[stat]+=1;overlaps[stat,independent_halves]+=1
                dim,p=all_paths[name]
                mask=sum(1<<j for j in axes)
                bits=sum(1<<a for j,a in enumerate(axes) if face>>j&1)
                if stat=="excluded":
                    raw=base64.b64decode(r["tree"],validate=True)
                    assert len(raw)==2*r["nodes"] and r["nodes"]%2==1
                    nodes+=r["nodes"]
                    print(name_indices[name],dim,mask,bits,target,r["tree"],r["id"],file=out)
                elif stat=="witness":
                    q=r["path"]
                    valid(q,dim)
                    assert len(q)>=target+1
                    assert {v for v in p if v&mask!=bits}=={v for v in q if v&mask!=bits}
                    assert not independent_halves
                    witnesses.append(dict(id=r["id"],edges=len(q)-1,improved_donor=len(q)>len(p)))
        exe=tmp/"patch-check.exe"
        subprocess.run([str(CSC),"/nologo","/optimize+","/out:"+str(exe),str(source)],check=True)
        call=subprocess.run([str(exe),str(data),str(tree_file)],capture_output=True,text=True)
        if call.returncode:raise RuntimeError(call.stderr or call.stdout)
        checked,total,replayed,early=map(int,call.stdout.split())
        assert checked==counts["excluded"] and total==nodes
    report=dict(group=args.group,codimension=c,target_edges=target,donors=names,expected=len(expected),
                observed=sum(counts.values()),missing=len(expected)-sum(counts.values()),status=dict(counts),
                all_excluded=counts["excluded"]==len(expected),enumerated_tree_nodes=total,
                independently_propagated_nodes=replayed,contradictions_before_recorded_splits=early,
                one_face_ledger_overlap={f"{s}:{n}":v for (s,n),v in sorted(overlaps.items())},
                witness_examples=witnesses,ledger_prefix_bytes=length,ledger_prefix_sha256=digest.hexdigest(),
                verifier_sha256=sha256(source.read_bytes()).hexdigest())
    output=HERE/(args.output or f"patch-audit-{args.group}-c{c}.json")
    tmp=output.with_suffix(".tmp")
    tmp.write_text(json.dumps(report,separators=(",",":"))+"\n",encoding="utf8")
    tmp.replace(output)
    print(args.group,len(expected),dict(counts),report["missing"],"verified nodes",replayed,flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("group",choices=["archive","controls"])
    ap.add_argument("--codim",type=int,default=2)
    ap.add_argument("--target",type=int)
    ap.add_argument("--start",type=int,default=0)
    ap.add_argument("--count",type=int)
    ap.add_argument("--output")
    main(ap.parse_args())
