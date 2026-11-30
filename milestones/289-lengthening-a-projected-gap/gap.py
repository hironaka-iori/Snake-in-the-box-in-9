"""Retain the ordered alternating anchors; allow extra projected steps in one gap of the anchor list."""
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile, ZIP_STORED
from collections import Counter
import sys
import json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(next(HERE.parent.glob("288-*"))))
from anchors import fixed,focus,rebuild,options,decide,save

def design(q,offset,gap,extra):
    original=fixed(len(q),2,offset)
    lo,hi=original[gap:gap+2]
    anchors=[i if i<=lo else i+extra for i in original]
    reference=q[:lo+1]+[None]*extra+q[lo+1:]
    domains=options(reference,0,9,anchors)
    for i,row in enumerate(domains):
        if reference[i] not in row:
            reference[i]=row[0] if row else None
    return reference,anchors,lo,hi

def evaluate(extra,seconds,target=192,skip=0,end=None):
    q=focus()
    result=HERE/f"extra-{extra}-target-{target}.jsonl"
    done={}
    if result.exists():
        done={(r["offset"],r["gap"]):r["status"] for r in map(json.loads,result.read_bytes().splitlines())}
    with TemporaryDirectory() as tmp:
        scratch=Path(tmp);tools=rebuild.masks.compilers(scratch)
        with ZipFile(HERE/f"extra-{extra}-proofs.zip","a",compression=ZIP_STORED) as pack, result.open("ab") as out:
            for off in (0,1):
                for g in range(len(fixed(len(q),2,off))-1):
                    if g<skip or (end is not None and g>=end) or done.get((off,g)) in ("witness","excluded"):continue
                    reference,anchors,l,r=design(q,off,g,extra)
                    row=decide(scratch,reference,0,9,anchors,target,0,scratch,tools,seconds)
                    row.update(offset=off,gap=g,left=l,right=r)
                    row.pop("domain_sizes");row.pop("anchors")
                    if row["status"]=="excluded":
                        pf=scratch/"proofs"/row["proof"]
                        if pf.name not in pack.NameToInfo:pack.write(pf,pf.name)
                        pf.unlink()
                    elif row["status"]=="witness":
                        row.pop("changed")
                    out.write((json.dumps(row,separators=(",",":"))+"\n").encode());out.flush()
                    if g%20==0 or row["status"]!='excluded':print(extra,off,g,row["status"],row.get('length'),flush=True)
                    if row.get("length",0)>=192:return

if __name__=="__main__":
    evaluate(*map(int,sys.argv[1:]))
