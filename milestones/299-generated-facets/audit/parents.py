"""Independently enumerate and compare every 189-edge parent over the original facets."""
import argparse
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path

from catalogue import HERE,PREV,ROUND,digest,read,save
spec=spec_from_file_location("generated_facet_census299",HERE/"census.py")
native=module_from_spec(spec)
spec.loader.exec_module(native)
NATIVE=native.NATIVE
enumerate_range=native.enumerate_range
identifying_map=native.identifying_map
merge=native.merge
normal=native.normal


def recorded():
    result={}
    inputs={}
    previous=PREV/"join"/"extended-189-harvest64.json"
    previous_name=str(previous.relative_to(ROUND.parent)).replace("\\","/")
    inputs[previous_name]=digest(previous)
    earlier=read(previous)["distinct_snakes"]
    assert len(earlier)==64
    for i,r in enumerate(earlier):
        assert len(r["path"])==190
        result.setdefault(normal(r["path"]),(previous_name,i,r["path"]))
    assert len(result)==64
    for p in sorted(ROUND.glob("joins-189-*.json")):
        data=read(p)
        assert data["target"]==189
        name=str(p.relative_to(ROUND.parent)).replace("\\","/")
        inputs[name]=digest(p)
        for i,r in enumerate(data["paths"]):
            assert len(r["path"])==190
            result.setdefault(normal(r["path"]),(name,i,r["path"]))
    return result,inputs


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--start",type=int,default=0)
    ap.add_argument("--count",type=int)
    ap.add_argument("--merge",nargs="+",type=Path)
    args=ap.parse_args()
    source=PREV/"join"/"extended.json"
    hashes=dict(original=digest(source),native=digest(NATIVE))
    assert hashes["original"]==read(PREV/"join_audit"/"extended-corpus-audit.json")["corpus_sha256"]
    forests=[r["points"] for r in read(source)]
    assert len(forests)==8278
    if args.merge:
        summary,rows=merge(args.merge,forests,189,hashes)
    else:
        first=args.start;end=min(first+args.count,len(forests)) if args.count is not None else len(forests)
        assert 0<=first<end<=len(forests)
        summary,rows=enumerate_range(forests,189,first,end)
    if summary["first"]!=0 or summary["last_exclusive"]!=len(forests):
        file=HERE/f"parents-part-{summary['first']}-{summary['last_exclusive']}.json"
        save(file,dict(sha256=hashes,summary=summary,witnesses=rows))
        print(summary,flush=True)
        return
    old=PREV/"join_audit"/"extended-census-190-0-8278.json"
    baseline=read(old)
    assert baseline["forests_sha256"]==hashes["original"]
    long={r["normal_word"]:r["count"] for r in rows if len(r["path"])>=191}
    assert long=={r["normal_word"]:r["count"] for r in baseline["witnesses"]}
    exact={r["normal_word"]:r for r in rows if len(r["path"])==190}
    primary,files=recorded()
    unmatched_native=sorted(exact.keys()-primary.keys())
    unmatched_primary=sorted(primary.keys()-exact.keys())
    classes=[]
    for w,r in sorted(exact.items()):
        # The native enumeration and the Python all-pairs check have already
        # verified this exact placement; the comparison below is against a
        # separately produced witness for the same shape.
        entry=dict(shape_sha256=sha256(w.encode("ascii")).hexdigest(),placements=r["count"],
                   source_side=r["from"],target_side=r["to"],axes=r["axes"],xor=r["xor"])
        if w in primary:
            filename,i,q=primary[w]
            entry.update(primary=[filename,i],primary_to_witness=identifying_map(q,r["path"]))
        else:
            entry["path"]=r["path"]
        classes.append(entry)
    assert len(classes)==len({c["shape_sha256"] for c in classes})
    result=dict(sha256=hashes,baseline_190_sha256=digest(old),primary_files_sha256=files,summary=summary,
                exact_189_classes=len(exact),exact_189_placements=sum(r["count"] for r in exact.values()),
                word_set_sha256=sha256(("\n".join(sorted(exact))+"\n").encode("ascii")).hexdigest(),
                complete_primary_comparison=not unmatched_native and not unmatched_primary,
                missing_from_primary=[sha256(w.encode("ascii")).hexdigest() for w in unmatched_native],
                absent_from_native=[sha256(w.encode("ascii")).hexdigest() for w in unmatched_primary],classes=classes)
    save(HERE/"parents-189.json",result)
    print(len(exact),"189-edge shapes;",result["exact_189_placements"],"placements;",
          len(unmatched_native),"missing from primary;",len(unmatched_primary),"absent from native",flush=True)


if __name__=="__main__":
    main()
