"""Check the generated facets against their actual 189-edge parents and both catalogues."""
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
ROUND=HERE.parent
PREV=ROUND.parent/"298-facet-reconstruction"
sys.path.insert(0,str(ROUND.parent/"297-bridge-48"))
from face_audit import isometry, permute, profiles


def read(p):
    return json.loads(p.read_bytes())


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def save(p,obj):
    tmp=p.with_suffix(".tmp")
    tmp.write_text(json.dumps(obj,separators=(",",":"))+"\n",encoding="utf8")
    tmp.replace(p)


def check_path(q):
    assert len(q)==len(set(q)) and q and min(q)>=0 and max(q)<512
    assert all(((v^w).bit_count()==1)==(j==i+1) for i,v in enumerate(q) for j,w in enumerate(q) if j>i)


def projected(q,axis,side):
    return frozenset((v&((1<<axis)-1))|((v>>(axis+1))<<axis) for v in q if (v>>axis)&1==side)

def word(q):
    def relabel(vertices):
        labels={}
        return bytes(labels.setdefault(v^w,len(labels)) for v,w in zip(vertices,vertices[1:]))
    return min(relabel(q),relabel(q[::-1]))


def main():
    original=PREV/"join"/"extended.json"
    new=ROUND/"new.json"
    base=read(original)
    additions=read(new)
    assert len(base)==8278 and digest(original)==read(PREV/"join_audit"/"extended-corpus-audit.json")["corpus_sha256"]
    points=[bytes(sorted(r["points"])) for r in base+additions]
    assert all(len(p)==len(set(p)) and p
               for p,r in zip(points,base+additions))
    @lru_cache(maxsize=128)
    def pointset(i):
        return frozenset(points[i])
    def key(profile):
        return b"".join(sorted(bytes(v) for v in profile.values()))
    @lru_cache(maxsize=128)
    def profile(i):
        return profiles(points[i],8)
    buckets=defaultdict(list)
    for i,p in enumerate(points):
        rows=profile(i);signature=key(rows)
        if i>=len(base):
            for j in buckets[signature]:
                assert isometry(pointset(i),pointset(j),8,rows,profile(j)) is None,(i,j,"equivalent classes")
        buckets[signature].append(i)

    previous_geometry=PREV/"join"/"descent.json"
    descent=read(previous_geometry)
    previous=PREV/"join"/descent["source_parent_file"]
    parents=read(previous)["distinct_snakes"]
    input_hashes={previous.name:digest(previous),previous_geometry.name:digest(previous_geometry)}
    collections={previous.name:parents}
    for p in sorted(ROUND.glob("joins-189-*.json")):
        collections[p.name]=read(p)["paths"]
        input_hashes[p.name]=digest(p)
    parent_shapes=set()
    for records in collections.values():
        for row in records:
            q=row["path"]; pm=row["axes"]
            assert len(q)==190 and sorted(pm)==list(range(8)) and 0<=row["shift"]<256
            assert 0<=row["first"]<len(base) and 0<=row["second"]<len(base)
            check_path(q)
            parent_shapes.add(word(q))
            assert set(q)=={permute(v,pm)^row["shift"] for v in points[row["first"]]}|{
                256+v for v in points[row["second"]]}

    source_maps=[]
    for index,row in enumerate(additions,len(base)):
        if "previous" in row:
            old=descent["new_classes"][row["previous"]]
            assert frozenset(old["points"])==pointset(index)
            refs=[[previous.name,*t] for t in old["sources"]]
        else:
            refs=[row["source"]]
        assert refs
        receipts=[]
        for name,n,a,s in refs:
            source=projected(collections[name][n]["path"],a,s)
            iso=isometry(source,pointset(index),8,profiles(source,8),profile(index))
            assert iso is not None,(index,name,n,a,s)
            shift,axes=iso
            assert {shift^permute(x,axes) for x in source}==pointset(index)
            receipts.append([name,n,a,s,shift,axes])
        source_maps.append(receipts)

    # Check the reverse inclusion as well: every occupied facet of every sampled
    # parent maps into the combined catalogue, including discarded duplicates.
    known={}
    occurrences=0
    for parents_in_file in collections.values():
        for r in parents_in_file:
            for a in range(9):
                for s in (0,1):
                    p=projected(r["path"],a,s); occurrences+=1
                    literal=bytes(sorted(p))
                    if literal in known:
                        continue
                    pr=profiles(p,8)
                    for i in buckets[key(pr)]:
                        match=isometry(p,pointset(i),8,pr,profile(i))
                        if match is not None:
                            shift,axes=match
                            assert {permute(v,axes)^shift for v in p}==pointset(i)
                            known[literal]=i
                            break
                    else:
                        raise ValueError(("unclassified parent facet",a,s,sorted(p)))
    assert set(range(len(base),len(points)))<=set(known.values())
    out=dict(original_sha256=digest(original),new_sha256=digest(new),source_files_sha256=input_hashes,
             old_classes=len(base),new_classes=len(additions),parent_records=sum(map(len,collections.values())),
             distinct_parent_shapes=len(parent_shapes),
             parent_facet_occurrences=occurrences,distinct_literal_parent_facets=len(known),
             new_source_maps=source_maps)
    save(HERE/"catalogue.json",out)
    print(out["new_classes"],"new classes,",occurrences,"sampled facet occurrences",flush=True)


if __name__=="__main__":
    main()
