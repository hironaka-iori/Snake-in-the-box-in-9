"""Check the complete decision tables and identify the changed 191 by an explicit cube isometry."""
from collections import Counter
from hashlib import sha256
from zipfile import ZipFile
import gzip
import json
from release import HERE, PREVIOUS, fixed, inputs, project, released, save, verify
from corners import shape


def isometry(first, second, dim):
    for reverse in (False, True):
        reference = second[::-1] if reverse else second
        if len(first) != len(reference):
            continue
        mapping = {}
        for x,y,z,w in zip(first,first[1:],reference,reference[1:]):
            k = (x^y).bit_length()-1
            v = (z^w).bit_length()-1
            if mapping.setdefault(k,v) != v:
                break
        else:
            if len(set(mapping.values())) != len(mapping):
                continue
            missing = iter(sorted(set(range(dim))-set(mapping.values())))
            permutation = [mapping[j] if j in mapping else next(missing) for j in range(dim)]
            def apply(v):
                return sum(1 << i for j,i in enumerate(permutation) if v & (1<<j))
            mask = reference[0] ^ apply(first[0])
            assert all(apply(v)^mask == w for v,w in zip(first,reference))
            return dict(reverse_reference=reverse,coordinate_images=permutation,translation=mask)


def main():
    seeds = json.loads((HERE/"seeds.json").read_bytes())
    bank = {shape(p):(tag,p) for tag,dim,p in inputs() if tag.startswith("191-")}
    focus = seeds["9"]["path"]
    name, p = bank[shape(focus)]
    iso = isometry(focus,p,9)
    assert iso and len(bank)==131
    records = [json.loads(l)["different"] for l in (PREVIOUS/"archive-results.jsonl").read_bytes().splitlines()]
    saved = [shape(r["path"]) for r in records if r.get("length")==191 and r["dimension"]==9]
    assert all(s in bank for s in saved)
    inventory = {}
    for prefix,seed,delta in [(f"{k}-{d:+d}-{task}",k,d) for k in ("9","8","98") for d in (-2,0,2)
                              for task in (["long","any"] if k=="9" and d else ["long"] if k=="9" or (k=="98" and d==0) else ["record"])]:
        data = seeds[seed]
        axis, q = data["axis"], data["q"]
        rows = [json.loads(l) for l in (HERE/(prefix+".jsonl")).read_bytes().splitlines()]
        pairs = {(r["parity"],r["index"]) for r in rows}
        expected = {(s,i) for s in (0,1) for i in fixed(len(q),2,s)[1:-1]}
        assert len(rows)==len(pairs) and pairs==expected
        with ZipFile(HERE/(prefix+".zip")) as pack:
            names=set()
            for r in rows:
                if r["status"]=="excluded":
                    names.add(r["proof"])
                    assert r["replay"].startswith("VERIFIED UNSAT")
                    assert sha256(gzip.decompress(pack.read(r["proof"]))).hexdigest()==r["raw_sha256"]
                else:
                    assert r["status"]=="witness"
                    verify(r["path"])
                    v=project(r["path"],axis)
                    left,right,pins=released(q,r["parity"],r["index"],delta)
                    assert len(v)==len(q)+delta and all(v[i]==x for i,x in pins)
                    assert r["length"]==len(r["path"])-1>=r["target"]
            assert set(pack.namelist())==names
        inventory[prefix]=dict(cases=len(rows),counts=Counter(r["status"] for r in rows),target=rows[0]["target"])
    optima=json.loads((HERE/"shortened-optima.json").read_bytes())
    for r in optima:
        assert r["lower"]==r["upper"]
        for d in r["decisions"]:
            if d["status"]=="witness":
                verify(d["path"])
            else:
                assert d["replay"].startswith("VERIFIED UNSAT")
                assert sha256(gzip.decompress((HERE/"proofs"/d["proof"]).read_bytes())).hexdigest()==d["raw_sha256"]
    save(HERE/"summary.json",dict(cases=inventory,shortened_maxima={r["index"]:r["lower"] for r in optima},
         archive_match=name,isometry=iso,previous_191_examples=len(saved),distinct_archived_shapes=len(set(saved))))
    print(name,iso,[(r["index"],r["upper"]) for r in optima],len(saved),len(set(saved)))


if __name__ == "__main__":
    main()
