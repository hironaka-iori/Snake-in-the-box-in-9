"""Identify 190-edge joins against both banks and classify the facets of all new snakes."""
from collections import Counter, defaultdict
import csv
from functools import lru_cache
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import sys
from zipfile import ZipFile

from joins import identifying_map, normal

PREV=Path(__file__).resolve().parents[2]/"297-bridge-48"


def new_facets(corpus, rows):
    if not rows:
        return []
    sys.path.insert(0,str(PREV))
    from face_audit import isometry, permute, profiles

    sets=[frozenset(r["points"]) for r in json.loads(corpus.read_bytes())]
    old_count=len(sets)
    by_signature=defaultdict(list)
    def signature(profile):
        return b"".join(sorted(bytes(v) for v in profile.values()))
    for i,p in enumerate(sets):
        by_signature[signature(profiles(p,8))].append(i)

    @lru_cache(maxsize=96)
    def target_profile(i):
        return profiles(sets[i],8)

    new=[]
    for r in rows:
        q=r["path"]
        hits=[]
        for a in range(9):
            for s in (0,1):
                p=frozenset((v&((1<<a)-1))|((v>>(a+1))<<a) for v in q if (v>>a)&1==s)
                profile=profiles(p,8)
                signature_key=signature(profile)
                bucket=by_signature[signature_key]
                for i in bucket:
                    found=isometry(p,sets[i],8,profile,target_profile(i))
                    if found is not None:
                        shift,axes=found
                        break
                else:
                    i=len(sets)
                    bucket.append(i);sets.append(p)
                    new.append(dict(id=i,points=sorted(p),first_shape=r["shape_sha256"],axis=a,side=s))
                    shift,axes=0,list(range(8))
                assert sorted(axes)==list(range(8)) and {shift^permute(v,axes) for v in p}==sets[i]
                hits.append(dict(axis=a,side=s,facet_class=i,catalogued=i<old_count,xor=shift,axes=axes))
        r["facets"]=hits
    return new


def classify_190(rows, summary, corpus, bank_file, audit):
    raw191=bank_file.read_bytes()
    with ZipFile(bank_file.parent/"record_snakes.csv.zip") as archive:
        raw190=archive.read("snakes_dim9_190.csv")
    assert sha256(raw190).hexdigest()==audit["bank190_csv_sha256"]
    assert sha256(raw191).hexdigest()==audit["bank191_sha256"]
    paths={f"191-{i}":v["vertex_sequence"] for i,v in enumerate(json.loads(raw191))}
    assert len(paths)==131
    paths.update({f"190-{i}":list(map(int,row["vertices"].split())) for i,row in
                  enumerate(csv.DictReader(StringIO(raw190.decode("utf8"))))})
    assert len(paths)==1173
    bank_codes=defaultdict(list)
    for name,p in paths.items():
        assert len(p)==1+int(name.split("-")[0])
        bank_codes[normal(p)].append(name)
    source_map={sha256(w.encode("ascii")).hexdigest():labels for w,labels in sorted(bank_codes.items())}
    assert len(source_map)==len(bank_codes)
    seen=set();covered=set();unknown=[];spectrum=defaultdict(Counter)
    for r in rows:
        q=r["path"];word=normal(q)
        assert word==r["normal_word"] and word not in seen and r["count"]>=1
        seen.add(word)
        code=sha256(word.encode("ascii")).hexdigest()
        r["shape_sha256"]=code
        r["archive_labels"]=bank_codes.get(word,[])
        assert r["archive_labels"]==source_map.get(code,[])
        bucket=spectrum[len(q)-1]
        bucket["placements"]+=r["count"]
        if r["archive_labels"]:
            covered.update(r["archive_labels"])
            r["archive_to_witness"]={label:identifying_map(paths[label],q) for label in r["archive_labels"]}
            bucket["known_shapes"]+=1
        else:
            unknown.append(r)
            bucket["new_shapes"]+=1
    assert sum(r["count"] for r in rows)==summary["solutions"]
    if summary["first"]==0 and summary["last_exclusive"]==summary["forests"]:
        assert covered==set(paths)
    facets=new_facets(corpus,unknown)
    summary.update(inequivalent=len(rows),known_source_shapes=len(seen)-len(unknown),
                   known_source_labels=len(covered),unarchived=len(unknown),
                   newly_supplied_facet_classes=len(facets),by_edges=dict(sorted(spectrum.items())))
    return dict(bank190_member="snakes_dim9_190.csv",bank190_csv_sha256=sha256(raw190).hexdigest(),
                bank191_sha256=sha256(raw191).hexdigest(),source_shape_sha256_to_labels=source_map,
                new_facet_representatives=facets)
