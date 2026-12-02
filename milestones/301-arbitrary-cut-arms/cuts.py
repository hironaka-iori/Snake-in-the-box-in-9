"""Join independently chosen archived segments at every possible cut."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
PREVIOUS=HERE.parent/"300-recutting-188"/"arms"
sys.path.insert(0,str(PREVIOUS))
from arms import old, vertices


def save(path,data):
    tmp=path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data,separators=(",",":"))+"\n",encoding="ascii")
    tmp.replace(path)


def name(word):
    order=sorted(set(word),key=word.index)
    return word.translate(bytes.maketrans(bytes(order),bytes(range(len(order)))))


def catalogue(donors,length):
    words={}
    for i,word in donors.items():
        for start in range(len(word)-length+1):
            window=word[start:start+length]
            for rev,w in ((False,window),(True,window[::-1])):
                words.setdefault(name(w),[i,start,rev])
    return words


def run_split(exe,source,donors,dim,total,cut):
    other=total-cut
    fixed=catalogue(donors,cut); moving=fixed if cut==other else catalogue(donors,other)
    left=list(fixed);right=list(moving)
    same=fixed is moving
    bank=left if same else left+right
    offset=0 if same else len(left)
    with source.open("w",encoding="ascii") as stream:
        for w in bank:print(",".join(map(str,vertices(w))),file=stream)
    result=subprocess.check_output(list(map(str,[exe,source,0,len(left),offset,offset+len(right),
                                                 "symmetric" if same else "all"])),text=True)
    info=dict(short=cut,long=other,short_shapes=len(left),long_shapes=len(right),
              short_word_sha256=sha256(b"".join(left)).hexdigest(),long_word_sha256=sha256(b"".join(right)).hexdigest())
    for line in result.splitlines():
        t=line.split()
        if t[0]=="PATH":
            a,b=left[int(t[1])],right[int(t[2])-offset]
            axes=list(map(int,t[3].split(",")))
            assert len(set(axes))==len(axes) and all(0<=j<dim for j in axes)
            q=list(map(int,t[4].split(",")))
            assert q==vertices(a)[::-1]+vertices([axes[j] for j in b])[1:] and len(q)==total+1
            old.valid(q,dim)
            info.update(path=q,short_donor=fixed[a],long_donor=moving[b],axes=axes)
        else:
            assert t[0] in ("DONE","STOP")
            info.update(exhaustive=t[0]=="DONE",pairs=int(t[1]),permutation_nodes=int(t[2]))
    expected=len(left)*(len(left)+1)//2 if same else len(left)*len(right)
    assert info["pairs"]==expected if info["exhaustive"] else "path" in info
    return info


def main(a):
    if a.group=="records":
        bank=HERE.parents[1]/"work/bank9.json"
        candidates={i:r["vertex_sequence"] for i,r in enumerate(old.read(bank))}
        assert len(candidates)==131 and all(len(q)==192 for q in candidates.values())
        reference=old.read(HERE.parent/"278-regrowing-two-free-ends/consecutive-overlap.json")
        assert reference["upper_bound_histograms"]["191"]=={"153":131}
        dim,total,first,last=9,192,39,96
    else:
        bank=HERE.parent/"248-rooted-arm-capacity/parents.json"
        candidates={r["donor_index"]:r["path"] for r in old.read(bank)["rows"] if r["edges"]==96}
        assert len(candidates)==11
        if a.group.startswith("q8-other"):
            for key in (15,16,17):del candidates[key]
        dim,total,first,last=8,98,2,49
        if a.group=="q8-other97":total,first,last=97,1,48
    for q in candidates.values():old.valid(q,dim)
    donors={i:bytes((x^y).bit_length()-1 for x,y in zip(q,q[1:])) for i,q in candidates.items()}
    dest=HERE/("cuts-"+a.group);dest.mkdir(exist_ok=True)
    with TemporaryDirectory() as scratch:
        w=Path(scratch);exe=w/"join.exe";src=PREVIOUS/"Join.cs"
        if dim==8:
            code=src.read_text(encoding="utf8")
            src=w/"Join8.cs"
            src.write_text(re.sub(r"\b9\b","8",code).replace("512","256"),encoding="utf8")
        subprocess.run([old.CSC,"/nologo","/optimize+",f"/out:{exe}",src],check=True)
        for cut in range(max(first,a.start),min(last,a.stop)+1):
            out=dest/f"{cut:02}.json"
            if out.exists():continue
            row=run_split(exe,w/"bank",donors,dim,total,cut)
            row.update(dimension=dim,bank_sha256=sha256(bank.read_bytes()).hexdigest(),native_sha256=sha256(src.read_bytes()).hexdigest())
            save(out,row)
            if "path" in row and dim==9:
                save(HERE/"longer-snake.json",row);return
            print(cut,row["pairs"],"witness" if "path" in row else "excluded",flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("group",choices=["records","q8","q8-other","q8-other97"])
    p.add_argument("--start",type=int,default=0);p.add_argument("--stop",type=int,default=96)
    main(p.parse_args())
