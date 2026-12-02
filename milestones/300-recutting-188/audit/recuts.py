"""Check facet births by exact cube maps and replay all constructive joins in one level."""
import argparse
from array import array
from collections import Counter, defaultdict
from functools import lru_cache
import gzip
from hashlib import sha256
import json
from pathlib import Path

# Import this round's census before loading the earlier geometric tools.
from parents import EARLIER, HERE, ROUND, census, closure, filehash, read, save
from fixed_point import check_path, isometry, permute, profiles, projected


def fields(file):
    """Stream the primary compressed object one record at a time."""
    decoder = json.JSONDecoder()
    with gzip.open(file,"rt",encoding="utf8") as stream:
        text, i = "", 0
        def more():
            nonlocal text, i
            block = stream.read(65536)
            text, i = text[i:]+block, 0
            return bool(block)
        def peek():
            nonlocal i
            while True:
                while i<len(text) and text[i].isspace():
                    i+=1
                if i<len(text):
                    return text[i]
                if not more():
                    return ""
        def take(expected):
            nonlocal i
            assert peek()==expected,(file,expected,peek())
            i+=1
        def value():
            nonlocal i
            while True:
                peek()
                try:
                    obj, end = decoder.raw_decode(text,i)
                    if end==len(text) and more():
                        continue
                    i=end
                    return obj
                except json.JSONDecodeError:
                    if not more(): raise
        take("{")
        while peek()!="}":
            k=value();take(":")
            if k in ("paths","facets"):
                take("[")
                while peek()!="]":
                    yield k,value()
                    if peek()!=",":break
                    take(",")
                take("]")
            else:
                yield k,value()
            if peek()!=",":break
            take(",")
        take("}")
        assert not peek()


def facet_index(points):
    buckets=defaultdict(list)
    direct={bytes(sorted(p)):i for i,p in enumerate(points)}
    assert len(direct)==len(points)

    @lru_cache(maxsize=128)
    def data(i):
        s=frozenset(points[i])
        return s,profiles(s,8)

    def signature(rows):
        return sha256(b"".join(sorted(bytes(v) for v in rows.values()))).digest()

    for i,points_i in enumerate(points):
        assert len(points_i)==len(set(points_i)) and points_i
        s,row=data(i)
        bucket=buckets[signature(row)]
        for j in bucket:
            t,other=data(j)
            assert isometry(s,t,8,row,other) is None,(i,j)
        bucket.append(i)

    @lru_cache(maxsize=8192)
    def classify(literal):
        if literal in direct:
            return direct[literal],0,list(range(8))
        s=frozenset(literal);rows=profiles(s,8)
        for i in buckets[signature(rows)]:
            t,other=data(i)
            match=isometry(s,t,8,rows,other)
            if match is not None:
                shift,axes=match
                assert {permute(v,axes)^shift for v in s}==t
                return i,shift,axes
        raise ValueError(("missing recut facet",list(literal)))
    return classify


def sources(level):
    points,_,_=closure.snapshot(7)
    old=read(EARLIER/"closure-census-7.json")
    known={r["normal_word"] for r in old["witnesses"]}
    del old
    first=0
    for n in range(1,level):
        before=len(points)
        source=ROUND/f"level-{n}.json.gz"
        expected=closure.fingerprint(points)
        metadata={}
        for key,row in fields(source):
            if key=="facets":
                points.append(bytes(row["points"]))
            elif key=="paths":
                known.add(census.normal(row["path"]))
            else:
                metadata[key]=row
        assert metadata["complete"] and metadata["input_hash"]==expected and metadata["first_new"]==first
        first=before
    return points,known,first


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("input",type=Path)
    ap.add_argument("--level",type=int,required=True)
    args=ap.parse_args()
    level=args.level
    file=(ROUND/args.input).resolve()
    points,known,first=sources(level)
    start=len(points);stamp=closure.fingerprint(points)
    paths=[];words=set();sources_of_new=[];metadata={}
    lengths=Counter()
    for key,r in fields(file):
        if key=="paths":
            q=r["path"];a,b=r["first"],r["second"]
            assert 0<=min(a,b) and first<=max(a,b)<start
            pm,offset=r["axes"],r["shift"]
            assert sorted(pm)==list(range(8)) and 0<=offset<256 and len(q)-1==r["edges"]
            assert set(q)=={permute(v,pm)^offset for v in points[a]}|{256+v for v in points[b]}
            check_path(q)
            w=census.normal(q)
            assert w not in known and w not in words
            words.add(w);paths.append(array("H",q));lengths[len(w)]+=1
        elif key=="facets":
            points.append(bytes(r["points"]))
            sources_of_new.append(r["source"])
        else:
            metadata[key]=r
    assert metadata["input_hash"]==stamp and metadata["input_size"]==start and metadata["first_new"]==first
    assert metadata["level"]==level and Counter({int(k):v for k,v in metadata["new_paths"].items()})==lengths
    assert metadata["new_facets"]==len(sources_of_new) and all(n>=metadata["target"] for n in lengths)
    primary_inputs={file.name:filehash(file)}
    if level==1:
        baseline=HERE/"parents-188.json"
        if not baseline.exists():
            raise ValueError("The independent parent census must be complete before auditing the full recut.")
        receipt=read(baseline);ledger=HERE/"exact-188.jsonl.gz"
        assert filehash(ledger)==receipt["parents_sha256"]
        assert metadata["complete"] and metadata["start"]==0 and metadata["stop"]==start
        assert metadata["counts"][-1][3:]==[receipt["summary"][k] for k in ("matched_footprints","exact_contacts","solutions")]
        with gzip.open(ledger,"rb") as inp:
            for line in inp:
                words.remove(json.loads(line)["normal_word"])
        assert not words
        primary_inputs[baseline.name]=filehash(baseline)
    source_maps=[];occurrences=0;origins=None
    if sources_of_new or file.name.startswith("level-"):
        identify=facet_index(points)
        seen=set()
        windows=set()
        in_window=Counter();events=Counter();classes=[set(),set()]
        if level==1:
            for r in read(EARLIER/"closure-census-7.json")["witnesses"]:
                q=r["path"]
                windows.update(census.normal(q[j:j+189]) for j in range(len(q)-188))
        for q in paths:
            window=(census.normal(q) in windows) if level==1 else False
            in_window[window]+=1
            for axis in range(9):
                for side in (0,1):
                    i,_,_=identify(bytes(sorted(projected(q,axis,side))))
                    seen.add(i);occurrences+=1
                    if level==1 and i>=start:
                        classes[window].add(i);events[window]+=1
        assert set(range(start,len(points)))<=seen
        for i,(n,a,s) in enumerate(sources_of_new,start):
            assert 0<=n<len(paths) and 0<=a<9 and s in (0,1)
            j,offset,axes=identify(bytes(sorted(projected(paths[n],a,s))))
            assert i==j
            source_maps.append([offset,axes])
        if level==1:
            origins=dict(distinct_seed_windows=len(windows),reachable_windows=in_window[True],other_parents=in_window[False],
                         new_facet_occurrences_on_windows=events[True],new_facet_occurrences_on_other_parents=events[False],
                         facets_only_from_windows=len(classes[1]-classes[0]),facets_from_both=len(classes[1]&classes[0]),
                         facets_only_from_other_parents=len(classes[0]-classes[1]))
            if (ROUND/"origins.json").exists():
                assert origins==read(ROUND/"origins.json")
    output=dict(inputs=primary_inputs,input_facets=start,catalogue_sha256=stamp,level=level,
                primary_complete=metadata["complete"],target=metadata["target"],paths=dict(lengths),
                extra_facets=len(sources_of_new),all_recut_occurrences=occurrences,
                distinct_expanded_facets=(len(points) if source_maps else None),origin_counts=origins,recut_to_stored=source_maps)
    save(HERE/(file.name.removesuffix(".json.gz")+"-geometry.json"),output)
    print(dict(lengths),"new paths;",len(sources_of_new),"new facets;",occurrences,"recuts.",flush=True)


if __name__=="__main__":
    main()
