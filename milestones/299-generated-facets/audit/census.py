"""Audit all two-facet joins and isolate those involving a generated facet."""
import argparse
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import json

from catalogue import HERE,PREV,ROUND,check_path,digest,read,save

spec=spec_from_file_location("independent_joins298",PREV/"join_audit"/"joins.py")
joins298=module_from_spec(spec)
spec.loader.exec_module(joins298)
normal=joins298.normal
identifying_map=joins298.identifying_map

NATIVE=PREV/"join_audit"/"Footprints.cs"
ADDITIVE=("h2","histogram_pairs","candidate_maps","matched_footprints","exact_contacts",
          "solutions","successful_pairs")


def inputs():
    old=PREV/"join"/"extended.json"
    new=ROUND/"new.json"
    hashes={"original":digest(old),"new":digest(new),"native":digest(NATIVE)}
    previous=[r["points"] for r in read(old)]
    forests=previous+[r["points"] for r in read(new)]
    n=len(previous)
    assert n==8278 and hashes["original"]==read(PREV/"join_audit"/"extended-corpus-audit.json")["corpus_sha256"]
    receipt=HERE/"catalogue.json"
    if receipt.exists():
        audit=read(receipt)
        if audit["new_sha256"]==hashes["new"]:
            assert audit["original_sha256"]==hashes["original"] and len(forests)==n+audit["new_classes"]
    return forests,n,hashes


def verify(row,forests,threshold):
    a,b=row["from"],row["to"]
    assert 0<=a<len(forests) and 0<=b<len(forests)
    pm=row["axes"];shift=row["xor"];q=row["path"]
    assert sorted(pm)==list(range(8)) and 0<=shift<256 and len(q)>threshold
    lower=set(forests[b])
    upper={256+(shift^sum(1<<t for j,t in enumerate(pm) if (v>>j)&1)) for v in forests[a]}
    assert set(q)==lower|upper
    check_path(q)
    assert row["normal_word"]==normal(q) and row["count"]>=1


def enumerate_range(forests,target,first,last):
    with TemporaryDirectory() as tmp:
        scratch=Path(tmp)
        inp=scratch/"input";executable=scratch/"join.exe";output=scratch/"answer"
        with inp.open("w",encoding="ascii") as f:
            for p in forests:
                print(",".join(map(str,p)),file=f)
        compiler=Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")
        subprocess.run([str(compiler),"/nologo","/optimize+",f"/out:{executable}",str(NATIVE)],check=True)
        subprocess.run([str(executable),str(inp),str(target),str(output),str(first),str(last-first),"census"],check=True)
        rows=list(map(json.loads,output.read_bytes().splitlines()))
    summary=rows.pop()
    assert (summary["first"],summary["last_exclusive"],summary["forests"],summary["threshold"])==(
        first,last,len(forests),target)
    for row in rows:
        verify(row,forests,target)
    assert sum(r["count"] for r in rows)==summary["solutions"]
    assert len({r["normal_word"] for r in rows})==len(rows)
    return summary,rows


def merge(parts,forests,target,hashes):
    boundaries=[]
    for p in parts:
        data=read(p)
        assert data["sha256"]==hashes and data["summary"]["threshold"]==target
        s=data["summary"]
        boundaries.append((s["first"],s["last_exclusive"],data))
    boundaries.sort(key=lambda item:item[:2])
    next_start=0
    total={k:0 for k in ADDITIVE}
    merged={}
    for start,stop,part in boundaries:
        assert start==next_start and start<stop<=len(forests)
        next_start=stop
        summary=part["summary"]
        assert summary["forests"]==len(forests)
        for k in ("h0","h1"):
            assert total.setdefault(k,summary[k])==summary[k]
        for k in ADDITIVE:
            total[k]+=summary[k]
        assert sum(r["count"] for r in part["witnesses"])==summary["solutions"]
        for r in part["witnesses"]:
            verify(r,forests,target)
            key=r["normal_word"]
            if key in merged:
                merged[key]["count"]+=r["count"]
            else:
                merged[key]=dict(r)
    assert next_start==len(forests)
    total.update(threshold=target,first=0,last_exclusive=len(forests),forests=len(forests))
    return total,list(merged.values())


def finish(result,old_count):
    summary=result["summary"]
    target=summary["threshold"]
    filename="extended-192-0-8278.json" if target==192 else "extended-census-191-0-8278.json"
    old_file=PREV/"join_audit"/filename
    old=read(old_file)
    assert old["forests_sha256"]==result["sha256"]["original"]
    old_summary=old["summary"]
    assert old_summary["first"]==0 and old_summary["last_exclusive"]==old_count
    extra={k:summary[k]-old_summary[k] for k in (*ADDITIVE,"h0","h1")}
    assert min(extra.values())>=0
    old_words={r["normal_word"]:r["count"] for r in old["witnesses"]}
    old_hits={}
    fresh=[]
    for r in result["witnesses"]:
        word=r["normal_word"]
        if max(r["from"],r["to"])<old_count:
            assert word in old_words
            old_hits[word]=r["count"]
        else:
            assert word not in old_words
            fresh.append(r)
    # Every facet of an archived 191-edge snake belongs to the old catalogue.
    # Thus no genuinely new facet can contribute another placement of an old shape.
    assert old_hits==old_words and sum(r["count"] for r in fresh)==extra["solutions"]
    result.update(old_census_sha256=digest(old_file),new_pair_counts=extra,
                  old_classes=old_count,new_classes=summary["forests"]-old_count,
                  new_snake_shapes=len(fresh),new_witnesses=fresh)
    del result["witnesses"]
    save(HERE/f"census-{target}.json",result)
    print("new-pair counts",extra,"distinct new paths",len(fresh),flush=True)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--target",type=int,choices=[191,192],default=192)
    parser.add_argument("--start",type=int,default=0)
    parser.add_argument("--count",type=int)
    parser.add_argument("--merge",nargs="+",type=Path)
    args=parser.parse_args()
    forests,n,hashes=inputs()
    if args.merge:
        s,rows=merge(args.merge,forests,args.target,hashes)
    else:
        first=args.start
        last=len(forests) if args.count is None else min(len(forests),first+args.count)
        if not 0<=first<last<=len(forests):
            raise ValueError("Empty or out-of-range source interval")
        s,rows=enumerate_range(forests,args.target,first,last)
    result=dict(sha256=hashes,summary=s,witnesses=rows)
    if s["first"]==0 and s["last_exclusive"]==len(forests):
        finish(result,n)
    else:
        out=HERE/f"part-{args.target}-{s['first']}-{s['last_exclusive']}.json"
        save(out,result)
        print(s,flush=True)


if __name__=="__main__":
    main()
