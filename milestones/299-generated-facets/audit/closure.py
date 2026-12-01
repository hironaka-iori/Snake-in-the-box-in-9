"""Enumerate every join of at least 189 edges over the final generated facet catalogue."""
import argparse
from functools import lru_cache
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path

from catalogue import HERE,PREV,ROUND,digest,read,save

spec=spec_from_file_location("independent_census299",HERE/"census.py")
census=module_from_spec(spec)
spec.loader.exec_module(census)


def fingerprint(points):
    h=sha256()
    for p in points:
        h.update(len(p).to_bytes(2,"big"))
        h.update(p)
    return h.hexdigest()


def snapshot(last):
    original=PREV/"join"/"extended.json"
    points=[bytes(r["points"]) for r in read(original)]
    gen2=ROUND/"generation2.json"
    added=[bytes(r["points"]) for r in read(gen2)]
    first=len(points)
    gen1=ROUND/"new.json"
    earlier=[bytes(r["points"]) for r in read(gen1)]
    assert added[:len(earlier)]==earlier
    first+=len(earlier)
    points+=added
    del added,earlier
    files={p.name:digest(p) for p in (original,gen1,gen2)}
    last_level=2
    for level in range(3,last+1):
        p=ROUND/"generations"/f"level-{level}.json"
        if not p.exists():break
        d=read(p)
        assert d["generation"]==level and d["complete"]
        assert (d["first_new"],d["inputs"],d["catalogue_sha256"])==(first,len(points),fingerprint(points))
        first=len(points)
        assert d["extra_facets"]==len(d["facets"])
        points.extend(bytes(row["points"]) for row in d["facets"])
        files[p.name]=digest(p);last_level=level
    assert len(set(points))==len(points)
    return points,last_level,files


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--level",type=int,default=7)
    ap.add_argument("--start",type=int,default=0)
    ap.add_argument("--count",type=int)
    ap.add_argument("--merge",nargs="+",type=Path)
    args=ap.parse_args()
    points,level,files=snapshot(args.level)
    hashes=dict(facets=fingerprint(points),native=digest(census.NATIVE))
    if args.merge:
        summary,rows=census.merge(args.merge,points,189,hashes)
    else:
        start=args.start
        end=len(points) if args.count is None else min(len(points),start+args.count)
        assert 0<=start<end<=len(points)
        summary,rows=census.enumerate_range(points,189,start,end)
    out=dict(sha256=hashes,summary=summary,witnesses=rows,level=level,source_files_sha256=files)
    if summary["first"]!=0 or summary["last_exclusive"]!=len(points):
        dest=HERE/f"closure-part-{level}-{summary['first']}-{summary['last_exclusive']}.json"
    else:
        dest=HERE/f"closure-census-{level}.json"
    save(dest,out)
    print(summary,"distinct shapes",len(rows),flush=True)


if __name__=="__main__":
    main()
