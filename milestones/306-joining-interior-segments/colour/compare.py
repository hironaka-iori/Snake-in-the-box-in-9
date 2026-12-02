"""Identify distinct 189-edge witnesses after comparison with the prior construction ledgers."""
import gzip
import json
from pathlib import Path
import sys
from colour import HERE,ROOT,key
sys.path.insert(0,str(HERE.parent/"parity"))
from seedpaths import facet_bank,archive_windows

def read(f):
    if f.suffix==".gz":
        with gzip.open(f,"rt") as z:return json.load(z)
    return json.loads(f.read_bytes())

def valid(q):
    pos={v:i for i,v in enumerate(q)}
    assert len(pos)==len(q)==190 and all(0<=v<512 for v in q)
    assert all((v^w).bit_count()==1 for v,w in zip(q,q[1:]))
    assert all(abs(i-pos.get(v^(1<<a),i))<=1 for i,v in enumerate(q) for a in range(9))

def main(filenames,out):
    previous=ROOT/"milestones/300-recutting-188"
    r299={key(q) for q in facet_bank("facet189").values()}
    r300=set()
    for f in sorted(previous.glob("level-*.json.gz")):
        if f.name!="level-1.json.gz":r300.update(key(r["path"]) for r in read(f)["paths"] if len(r["path"])==190)
    for name in ("joins","closure"):
        with gzip.open(previous/"tips"/f"{name}-witnesses.jsonl.gz","rt") as z:
            for line in z:
                q=json.loads(line)["path"]
                if len(q)==190:r300.add(key(q))
    r300.update(key(r["path"]) for r in read(previous/"bridges-10.json")["paths"] if len(r["path"])==190)
    windows=archive_windows(189)
    assert len(r299)==2616 and len(r300)==806 and len(windows)==1794
    old=r299|r300|windows
    seen={};origins={}
    seed=read(HERE.parent/"parity/189-reconstructions.json")
    for r in seed["outside_all"]:
        q=r["vertices"];valid(q);k=key(q);assert k not in old
        seen[k]=dict(vertices=q,archive=None,source="../parity/189-reconstructions.json",donor=r["source"] if "source" in r else r.get("donor"));origins[k]=["square"]
    for filename in filenames:
        records=read(HERE/filename)
        for i,r in enumerate(records["witnesses"]):
            q=r["vertices"]
            if len(q)!=190:continue
            valid(q);k=key(q)
            if k in old:continue
            origins.setdefault(k,[]).append(filename+"#"+str(i))
            seen.setdefault(k,dict(vertices=q,archive=None,source=filename,row=i))
    report=dict(fields="Canonical transition words allow reversal, translation and any coordinate permutation.",
                facet299=len(r299),supplement300=len(r300),intersection299_300=len(r299&r300),window_shapes=len(windows),
                prior_union=len(old),input=filenames,distinct=len(seen),by_first_source={},
                outside_all=list(seen.values()))
    for r in seen.values():report["by_first_source"][r["source"]]=1+report["by_first_source"].get(r["source"],0)
    f=HERE/out;f.write_text(json.dumps(report,separators=(",",":"))+"\n",encoding="ascii")
    print(out,report["prior_union"],report["distinct"],report["by_first_source"])
if __name__=="__main__":main(sys.argv[2:],sys.argv[1])
