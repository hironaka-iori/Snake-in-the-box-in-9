"""Exhaust two deletions and two insertions around every distinct one- or two-chord join."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from joins import identifying_map, normal

HERE=Path(__file__).resolve().parent
JOIN=HERE.parent/"join"


def direct(path):
    assert len(path)==len(set(path)) and all(0<=v<512 for v in path)
    assert all(((v^w).bit_count()==1)==(j==i+1) for i,v in enumerate(path)
               for j,w in enumerate(path) if j>i)


def sources():
    classes={}
    digests={}
    for label,file in [("extended","extended-192-near3.json"),("perturbed","perturbed-192-near2.json")]:
        raw=(JOIN/file).read_bytes()
        data=json.loads(raw)
        assert data["complete"] and data["target"]==192 and data["dimension"]==9
        digests[file]=sha256(raw).hexdigest()
        supplied=Counter(len(r["chords"]) for r in data["near"])
        for h in (1,2):
            assert supplied[h]==data["connected_chains_within_limit"].get(str(h),0)
        for i,row in enumerate(data["near"]):
            if len(row["chords"]) not in (1,2):
                continue
            walk=row["path"];position={v:j for j,v in enumerate(walk)}
            assert len(position)==len(walk) and all(0<=v<512 for v in walk)
            assert all((v^w).bit_count()==1 for v,w in zip(walk,walk[1:]))
            chords=sorted([a,position[v^(1<<j)]] for a,v in enumerate(walk) for j in range(9)
                          if position.get(v^(1<<j),-1)>a+1)
            assert chords==sorted(row["chords"])
            w=normal(walk)
            record=classes.setdefault(w,dict(path=walk,chords=chords,walk_shape=sha256(w.encode()).hexdigest(),
                                              origins=[]))
            record["origins"].append([label,i])
    def priority(r):
        tips={0,len(r["path"])-1}
        interior=all(not tips.intersection(c) for c in r["chords"])
        return -len(r["path"]),not interior,len(r["chords"]),r["walk_shape"]
    return sorted(classes.values(),key=priority),digests


def trims(bases,bank):
    inventory={}
    appearances=Counter()
    for i,r in enumerate(bases):
        walk=r["path"]
        for start in range(len(walk)):
            stop=min((b for a,b in r["chords"] if a>=start),default=len(walk))
            if stop-start>=193:
                q=walk[start:stop]
                direct(q)
                return inventory,appearances,dict(case=i,path=q,removed=walk[:start]+walk[stop:],
                                                   added=[],method="consecutive interval")
            if stop-start<192:
                continue
            q=walk[start:start+192]
            w=normal(q)
            appearances["all"]+=1
            one_end=start==0 or start+192==len(walk)
            if one_end:
                appearances["one_end"]+=1
            if w not in inventory:
                direct(q)
                donor=bank.get(w)
                entry=dict(case=i,removed_left=start,removed_right=len(walk)-start-192,
                           one_end=one_end,archive_donor=None if donor is None else donor[0],
                           occurrences=0,one_end_occurrences=0)
                if donor is None:
                    entry["path"]=q
                else:
                    entry["archive_map"]=identifying_map(donor[1],q)
                inventory[w]=entry
            entry=inventory[w]
            entry["occurrences"]+=1
            entry["one_end_occurrences"]+=int(one_end)
    return inventory,appearances,None


def main():
    bases,digests=sources()
    bank_file=HERE.parents[2]/"work"/"bank9.json"
    bank={normal(r["vertex_sequence"]):(i,r["vertex_sequence"]) for i,r in
          enumerate(json.loads(bank_file.read_bytes()))}
    assert len(bank)==131
    inventory,appearances,positive=trims(bases,bank)
    counts=Counter()
    native=[]
    if positive is None:
        with TemporaryDirectory() as temp:
            scratch=Path(temp)
            inp=scratch/"walks"
            out=scratch/"out.jsonl"
            exe=scratch/"Edits.exe"
            inp.write_text("".join(",".join(map(str,r["path"]))+"\n" for r in bases),encoding="ascii")
            compiler=Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")
            subprocess.run([str(compiler),"/nologo","/optimize+",f"/out:{exe}",str(HERE/"edits.cs")],check=True)
            subprocess.run([str(exe),str(inp),str(out)],check=True)
            native=list(map(json.loads,out.read_bytes().splitlines()))
        for i,row in enumerate(native):
            assert row["case"]==i
            p=bases[i]["path"]
            if "path" in row:
                new=row["path"]
                direct(new)
                assert len(new)>=193 and len(row["added"])<=2 and len(row["removed"])<=2
                assert set(new)-set(p)==set(row["added"]) and set(p)-set(new)==set(row["removed"])
                positive={k:row[k] for k in ("case","added","removed","path")}|dict(method="two deletions and two additions")
            else:
                assert row["deletion_sets"]==1+len(p)+len(p)*(len(p)-1)//2
            for k in ("deletion_sets","admissible_after_degree_and_size","added_sets","connectivity_checks"):
                counts[k]+=row[k]
        assert positive or len(native)==len(bases)
    classifications={k:v for k,v in sorted(inventory.items())}
    result=dict(archive_sha256=sha256(bank_file.read_bytes()).hexdigest(),sources_sha256=digests,
                submitted=sum(len(r["origins"]) for r in bases),distinct=len(bases),
                lengths_and_chords=dict(Counter(f"{len(r['path'])}/{len(r['chords'])}" for r in bases)),
                complete=positive is None,positive=positive,totals=dict(counts),
                trim_191=dict(occurrences=appearances,classes=len(inventory),
                              unarchived=sum(e["archive_donor"] is None for e in inventory.values()),
                              one_end_unarchived=sum(e["archive_donor"] is None and e["one_end_occurrences"]>0
                                                     for e in inventory.values()),witnesses=classifications),
                cases=[{k:r[k] for k in ("walk_shape","origins","chords")}|{"vertices":len(r["path"])}
                       for r in bases],native=native)
    (HERE/"edits-results.json").write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf8")
    print("walks",result["submitted"],"classes",len(bases),result["lengths_and_chords"],
          "191 trims",len(inventory),"unarchived",result["trim_191"]["unarchived"],
          "counts",dict(counts),"positive",None if positive is None else len(positive["path"])-1,flush=True)


if __name__=="__main__":
    main()
