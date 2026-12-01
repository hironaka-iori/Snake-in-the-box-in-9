"""Compare all independently chosen archive face patterns through their exact crossing sites."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
PREV=HERE.parents[1]/"297-bridge-48"

def normal(path):
    def directed(q):
        labels={}
        return "".join(str(labels.setdefault(a^b,len(labels))) for a,b in zip(q,q[1:]))
    return min(directed(path),directed(path[::-1]))


def identifying_map(source,target):
    for reverse,p in ((False,source),(True,source[::-1])):
        if len(p)!=len(target):
            continue
        perm={}
        for u,v,x,y in zip(p,p[1:],target,target[1:]):
            a=(u^v).bit_length()-1
            b=(x^y).bit_length()-1
            if perm.setdefault(a,b)!=b:
                break
        else:
            if len(set(perm.values()))!=len(perm):
                continue
            missing=iter(sorted(set(range(9))-set(perm.values())))
            axes=[perm[a] if a in perm else next(missing) for a in range(9)]
            def rotate(v):
                return sum(1<<b for a,b in enumerate(axes) if v>>a&1)
            xor=target[0]^rotate(p[0])
            assert [rotate(v)^xor for v in p]==target
            return dict(reverse=reverse,axes=axes,xor=xor)
    raise ValueError("An archive label did not supply an isometry")


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--target",type=int,default=192)
    ap.add_argument("--extended",action="store_true")
    census=ap.add_mutually_exclusive_group()
    census.add_argument("--classify-191",action="store_true")
    census.add_argument("--classify-190",action="store_true")
    ap.add_argument("--output",type=Path)
    ap.add_argument("--start",type=int,default=0)
    ap.add_argument("--count",type=int)
    args=ap.parse_args()
    if args.classify_191:
        args.target=191
    if args.classify_190:
        if not args.extended:
            raise ValueError("The two-bank descent census requires --extended")
        args.target=190
    if args.target<190 or args.start<0 or (args.count is not None and args.count<1):
        raise ValueError("Expected a threshold of at least 190 and a nonempty index range")
    faces=PREV/"faces-archive.json"
    bank=PREV.parents[1]/"work"/"bank9.json"
    groups=json.loads(faces.read_bytes())
    donors=json.loads(bank.read_bytes())
    forests=[]
    if args.extended:
        faces=HERE.parent/"join"/"extended.json"
        audit=json.loads((HERE/"extended-corpus-audit.json").read_bytes())
        assert audit["distinct"]==8278 and audit["labelled"]==1173*18
        assert audit["corpus_sha256"]==sha256(faces.read_bytes()).hexdigest()
        forests=[row["points"] for row in json.loads(faces.read_bytes())]
    else:
        assert len(groups)==1138 and sum(map(len,groups))==2358
        for g in groups:
            tag,axis,side=g[0]
            path=donors[int(tag.split("-")[1])]["vertex_sequence"]
            forest=sorted((v&((1<<axis)-1))|((v>>(axis+1))<<axis)
                          for v in path if v>>axis&1==side)
            assert len(forest)==len(set(forest))
            forests.append(forest)
    with TemporaryDirectory() as temp:
        scratch=Path(temp)
        inp=scratch/"forests"
        exe=scratch/"Footprints.exe"
        output=scratch/"matches"
        inp.write_text("".join(",".join(map(str,row))+"\n" for row in forests),encoding="ascii")
        compiler=Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")
        subprocess.run([str(compiler),"/nologo","/optimize+",f"/out:{exe}",str(HERE/"Footprints.cs")],check=True)
        command=[str(exe),str(inp),str(args.target),str(output),str(args.start),
                 str(args.count if args.count is not None else len(forests))]
        if args.classify_191 or args.classify_190:
            command.append("census")
        subprocess.run(command,check=True)
        rows=[json.loads(l) for l in output.read_bytes().splitlines()]
    summary=rows.pop()
    for row in rows:
        perm=row["axes"]
        def map_site(v):
            return row["xor"]^sum(1<<a for i,a in enumerate(perm) if v>>i&1)
        path=row["path"]
        assert sorted(perm)==list(range(8))
        assert set(path)==set(forests[row["to"]])|{256+map_site(v) for v in forests[row["from"]]}
        assert len(set(path))==len(path)>args.target
        assert all(((u^v).bit_count()==1)==(j==i+1) for i,u in enumerate(path) for j,v in enumerate(path) if j>i)
    reference={}
    if args.classify_190:
        from descent import classify_190
        reference=classify_190(rows,summary,faces,bank,audit)
    elif args.classify_191:
        by_word={normal(r["vertex_sequence"]):i for i,r in enumerate(donors)}
        assert len(by_word)==len(donors)==131
        produced=set()
        archived=set()
        for row in rows:
            word=normal(row["path"])
            assert word==row["normal_word"] and word not in produced and row["count"]>=1
            produced.add(word)
            bank_id=by_word.get(word)
            row["archive_donor"]=bank_id
            if bank_id is not None:
                archived.add(bank_id)
                row["archive_to_witness"]=identifying_map(donors[bank_id]["vertex_sequence"],row["path"])
        assert sum(row["count"] for row in rows)==summary["solutions"]
        if summary["first"]==0 and summary["last_exclusive"]==len(forests):
            assert len(archived)==131
        summary.update(inequivalent=len(rows),archive=len(archived),outside_archive=len(produced)-len(archived))
    else:
        assert summary["successful_pairs"]==len(rows)
    result=dict(summary=summary,forests_sha256=sha256(faces.read_bytes()).hexdigest(),
                bank_sha256=sha256(bank.read_bytes()).hexdigest(),witnesses=rows,**reference)
    label="extended" if args.extended else "joins"
    if args.classify_191 or args.classify_190:
        label+="-census"
    dest=args.output or HERE/f"{label}-{args.target}-{summary['first']}-{summary['last_exclusive']}.json"
    dest.write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf8")
    print(summary,flush=True)


if __name__=="__main__":
    main()
