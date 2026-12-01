"""Verify every source-to-class cube map without the catalogue's canonical-frame algorithm."""
from collections import defaultdict
import csv
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import sys
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
PREV=HERE.parents[1]/"297-bridge-48"
ROOT=PREV.parents[1]
sys.path.insert(0,str(PREV))
from face_audit import isometry, permute, profiles
from patch_audit import valid


def main():
    corpus=HERE.parent/"join"/"extended.json"
    raw=corpus.read_bytes()
    bank_raw=(ROOT/"work"/"bank9.json").read_bytes()
    with ZipFile(ROOT/"work"/"record_snakes.csv.zip") as archive:
        csv_raw=archive.read("snakes_dim9_190.csv")
    expected=json.loads((PREV.parent/"244-190-path-construction"/"results.json").read_bytes())
    assert sha256(csv_raw).hexdigest()==expected["member_sha256"]
    paths={f"191-{i}":r["vertex_sequence"] for i,r in enumerate(json.loads(bank_raw))}
    assert len(paths)==131
    paths.update({f"190-{i}":list(map(int,r["vertices"].split())) for i,r in
                  enumerate(csv.DictReader(StringIO(csv_raw.decode("utf8"))))})
    assert len(paths)==1173
    for name,path in paths.items():
        valid(path,9)
        assert len(path)==int(name.split("-")[0])+1

    groups=json.loads(raw)
    assert len(groups)==8278
    seen=defaultdict(list)
    covered=set()
    maps=[]
    for i,row in enumerate(groups):
        target=frozenset(row["points"])
        assert len(target)==len(row["points"]) and target and min(target)>=0 and max(target)<256
        target_profile=profiles(target,8)
        # An exact fingerprint of the multiset; any collision is examined by a
        # full map search, so distinctness does not rely on a digest.
        key=b"".join(sorted(bytes(v) for v in target_profile.values()))
        for j in seen[key]:
            other=frozenset(groups[j]["points"])
            assert isometry(target,other,8,target_profile,profiles(other,8)) is None
        seen[key].append(i)
        witnesses=[]; cached={}
        assert row["sources"]
        for name,axis,side in row["sources"]:
            label=(name,axis,side)
            assert label not in covered and 0<=axis<9 and side in (0,1)
            covered.add(label)
            source=frozenset((v&((1<<axis)-1))|((v>>(axis+1))<<axis) for v in paths[name]
                             if (v>>axis)&1==side)
            if source not in cached:
                match=isometry(source,target,8,profiles(source,8),target_profile)
                assert match is not None
                offset,perm=match
                assert sorted(perm)==list(range(8)) and {offset^permute(v,perm) for v in source}==target
                cached[source]=[offset,perm]
            witnesses.append(cached[source])
        maps.append(witnesses)
    assert covered=={(name,a,s) for name in paths for a in range(9) for s in (0,1)}
    result=dict(corpus_sha256=sha256(raw).hexdigest(),bank191_sha256=sha256(bank_raw).hexdigest(),
                bank190_csv_sha256=sha256(csv_raw).hexdigest(),donors=len(paths),labelled=len(covered),
                distinct=len(groups),maps=maps)
    (HERE/"extended-corpus-audit.json").write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf8")
    print(len(covered),"labelled facets,",len(groups),"pairwise inequivalent representatives")


if __name__=="__main__":
    main()
