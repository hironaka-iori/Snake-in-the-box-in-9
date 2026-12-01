"""Verify the witness, shape, formula and LRAT evidence in the wider reconstruction."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import gzip
import json
import shutil

import branch
from search import HERE, closure


def ledger(name):
    return [json.loads(s) for s in (HERE/name).read_bytes().splitlines()]


def normal(path):
    axes = [(a ^ b).bit_length()-1 for a,b in zip(path,path[1:])]
    def rename(word):
        ordering = list(dict.fromkeys(word))
        return "".join(str(ordering.index(a)) for a in word)
    return min(rename(axes),rename(axes[::-1]))


def digest(value):
    return sha256(json.dumps(value,separators=(",",":")).encode("ascii")).hexdigest()


def capacity(path):
    pins=set(path)
    nbr={v:{v^(1<<j) for j in range(9)} for v in range(512)}
    saturated={v for v in pins if len(nbr[v]&pins)==2}
    candidates=pins|{v for v in range(512) if len(nbr[v]&pins)<=2 and nbr[v].isdisjoint(saturated)}
    todo=[path[0]]
    seen=set(todo)
    for v in todo:
        extra=(nbr[v]&candidates)-seen
        todo.extend(extra)
        seen.update(extra)
    assert pins<=seen
    odd=sum(v.bit_count()%2 for v in seen)
    return len(seen),odd,min(len(seen),2*min(odd,len(seen)-odd)+1)-1


def check_flips(parents):
    data=json.loads((HERE/"changed-middles.json").read_bytes())
    counts=Counter()
    for source,r in parents.items():
        p=r["path"]
        original=set(p)
        for i in range(1,len(p)-1):
            candidates=set(closure.cube.NEAR[p[i-1]]) & set(closure.cube.NEAR[p[i+1]]) - original
            for w in candidates:
                if (set(closure.cube.NEAR[w]) & original)-{p[i-1],p[i+1],p[i]}:
                    continue
                q=p[:i]+[w]+p[i+1:]
                key=normal(q)
                counts[key]+=1
    assert counts=={key:r["derivations"] for key,r in data.items()}
    for key,r in data.items():
        p=parents[r["source"]]["path"]
        q=r["path"]
        i=r["index"]
        assert 0<i<len(p)-1 and normal(q)==key and q[:i]==p[:i] and q[i+1:]==p[i+1:]
        assert (p[i]^q[i]).bit_count()==2 and q[i]==p[i-1]^p[i]^p[i+1]
        closure.cube.verify(q)
    return data


def check_catalogues(bank,windows):
    large = json.loads((HERE/"middles.json").read_bytes())
    short = json.loads((HERE/"short-middles.json").read_bytes())
    short_bank = [(k,p) for k,(d,p) in bank.items() if k.startswith("190-") and d==9]
    assert len(short_bank)==short["donors"]==1042 and digest(short_bank)==short["donor_bank_sha256"]
    direct_counts = Counter()
    short_counts = Counter()
    for cat,counts,donor_key in [(large,direct_counts,"seed"),(short["classes"],short_counts,"donor")]:
        for key,r in cat.items():
            path = r["path"]
            closure.cube.verify(path)
            assert normal(path)==key and max(path)<512 and min(path)>=0
            source = bank[r[donor_key]][1]
            perm,shift = r["perm"],r["translation"]
            assert sorted(perm)==list(range(9)) and 0<=shift<512
            image=[shift ^ sum(1<<perm[j] for j in range(9) if v&(1<<j)) for v in source]
            i=image.index(path[0])
            end=i+len(path)-1
            assert image[i:end+1]==path
            fits=[]
            for s,n in r["windows"].items():
                assert n>=1
                counts[int(s)]+=n
                pins=windows[int(s)]
                if pins <= set(path) and path[0] in pins and path[-1] in pins:
                    fits.append(int(s))
            assert fits
            if donor_key=="donor":
                assert r["indices"]==[i,end] and r["start"] in fits and r["path_sha256"]==digest(path)
    assert dict(short_counts)=={int(k):v for k,v in short["images"].items()}
    splices=ledger("splices.jsonl")
    assert len(splices)==8 and {r["start"] for r in splices}==windows.keys()
    for r in splices:
        if r["start"] in direct_counts:
            assert r["compatible_images"]==direct_counts[r["start"]]
        assert r["counts"]["length_eligible_pairs"]>=r["counts"]["length_and_pin_eligible_pairs"]
    return large,short["classes"]


def formula_record(row,path,pins,branched,work,checker):
    target=row["target"]
    assert target in (191,192) and row["dimension"]==9
    if branched:
        port,opts=branch.endpoint(pins,branch.model.possibilities(9,pins))
        assert port==row["port"] and opts==row["choices"]
        f,x=branch.constrained(path,pins,9,192,row["selected_neighbour"])
    else:
        f,x=branch.degree_formula(path,pins,9,target)
    cnf=work/"audit.cnf"
    assert f.save(cnf)==row["base_cnf"] and len(x)==row["optional_vertices"]
    for cycle in row["cycles"]:
        f.clauses.append(closure.cube.cycle_clause(cycle,pins,x))
    assert f.save(cnf)==row["cnf_sha256"]
    if row["status"]=="excluded":
        archive=work/"replay.lrat.gz"
        with ZipFile(HERE/row["volume"]) as z, z.open(row["proof"]) as source, archive.open("wb") as out:
            shutil.copyfileobj(source,out)
        h=sha256()
        with gzip.open(archive,"rb") as inp:
            for block in iter(lambda:inp.read(1048576),b""):
                h.update(block)
        assert h.hexdigest()==row["raw_sha256"]
        verdict=closure.cube.rebuild.masks.p.check_proof(cnf,archive,checker)
        assert verdict==row["replay"] and verdict.startswith("VERIFIED UNSAT")
    elif row["status"]=="witness":
        p=row["path"]
        closure.cube.verify(p)
        assert pins<=set(p) and len(p)-1==row["length"]>=target and 0<=min(p)<=max(p)<512
        if branched:
            v=row["selected_neighbour"]
            assert set(p).intersection(row["choices"])==({v} if v is not None else set())
    else:
        assert row["status"]=="open"


def main():
    bank=closure.donors()
    p=bank["changed-9"][1]
    windows={r["start"]:{p[i] for a,b in r["blocks"] for i in range(a,b+1)}
             for r in closure.cases("changed-9",9,p,16,80,12)}
    assert len(windows)==8 and all(len(s)==80 for s in windows.values())
    large,short=check_catalogues(bank,windows)
    changed=check_flips(large)
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        checker=closure.cube.rebuild.masks.compilers(work)[0]
        proof_sources={}
        summary={}
        for filename,cat,branched in [("decisions.jsonl",None,False),("branches.jsonl",None,True),
                                     ("middle-decisions.jsonl",large,False),("short-middle-decisions.jsonl",short,False),
                                     ("changed-middle-decisions.jsonl",changed,False)]:
            latest={}
            for r in ledger(filename):
                latest[r["id"]]=r
            if cat is not None:
                assert latest.keys()==cat.keys()
            for key,r in latest.items():
                if r["status"]=="transferred":
                    if cat is short:
                        src=proof_sources["middle-decisions.jsonl",key]
                        assert normal(large[key]["path"])==normal(cat[key]["path"])==key
                        assert r["target"]==192 and r["source"]=="middle-decisions.jsonl"
                        assert (src["cnf_sha256"],src["raw_sha256"])==(r["source_cnf"],r["source_proof_sha256"])
                    else:
                        assert cat is changed
                        source,cnf=r["source"]
                        assert source in ("middle-decisions.jsonl","short-middle-decisions.jsonl")
                        assert proof_sources[source,key]["cnf_sha256"]==cnf
                        assert normal(cat[key]["path"])==key
                    continue
                if r["status"]=="capacity":
                    assert cat is not None and r["target"]==192
                    assert capacity(cat[key]["path"])==(r["possible"],r["odd"],r["edge_upper"])
                    assert r["edge_upper"]<r["target"]
                    continue
                path=cat[key]["path"] if cat is not None else p
                pins={path[i] for a,b in r["blocks"] for i in range(a,b+1)}
                assert pins==(set(path) if cat is not None else windows[r["start"]])
                formula_record(r,path,pins,branched,work,checker)
                if cat is not None and r["status"]=="excluded":
                    proof_sources[filename,key]=r
            summary[filename]=dict(Counter(r["status"] for r in latest.values()))
            print(filename,summary[filename],flush=True)
        from bridge import parent
        path,a,b=parent()
        bridge_rows={r["id"]:r for r in ledger("bridge-decisions.jsonl")}
        for row in bridge_rows.values():
            assert row["target"]==191
            left,right=row["left"],row["right"]
            q=path[a-left:b+right+1]
            if row["status"]=="capacity":
                assert capacity(q)==(row["possible"],row["odd"],row["edge_upper"])
            else:
                formula_record(row,q,set(q),False,work,checker)
        summary["bridge-decisions.jsonl"]=dict(Counter(r["status"] for r in bridge_rows.values()))
    (HERE/"audit.json").write_text(json.dumps(summary,indent=2)+"\n",encoding="utf8")


if __name__=="__main__":
    main()
