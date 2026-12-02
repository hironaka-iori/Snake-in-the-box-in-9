"""Compare the near-maximal paths with the complete donor banks and regrow their tips."""
import csv
import io
import json
from collections import Counter
from zipfile import ZipFile
from search import HERE,ROOT,normal


def word(q):
    steps=[x^y for x,y in zip(q,q[1:])]
    return min(normal(steps),normal(steps[::-1]))


def run():
    archive={word(r["vertex_sequence"]) for r in json.loads((ROOT/"work/bank9.json").read_bytes())}
    with ZipFile(ROOT/"work/record_snakes.csv.zip") as z:
        rows=csv.DictReader(io.StringIO(z.read("snakes_dim9_190.csv").decode()))
        archive.update(word(list(map(int,r["vertices"].split()))) for r in rows)
    assert len(archive)==1173
    seen={};censuses={}
    for f in sorted(HERE.glob("q9-k*-from190.json")):
        r=json.loads(f.read_bytes()); k=r["k"]; limit=r["maximum_missing"]
        donors=sorted(w for w in archive if len(w)==191)
        windows={normal(w[j:j+k]) for s in donors for w in (s,s[::-1]) for j in range(len(w)-k+1)}
        def cost(w):return sum(normal(w[j:j+k]) not in windows for j in range(len(w)-k+1))
        expected={w for w in archive if len(w)==190 and cost(w)<=limit}
        actual={}
        for item in r["new_paths"]:
            if item["edges"]==190:
                q=item["vertices"];key=word(q)
                assert cost(key)==len(item["missing_window_positions"])
                actual[key]=q;seen[key]=q
        if r["complete"] and r["start"]==0 and r["stop"]==r["roots"]:
            assert expected<=actual.keys()
        censuses[f.name]=dict(known_eligible=len(expected),known_recovered=len(actual.keys()&expected),
                              other_shapes=len(actual.keys()-archive))
    hi=Counter();reached={191:set(),192:set()};fresh={}
    for key,q in seen.items():
        current=[q];best=190
        for target in (191,192):
            next_paths={}
            for path in current:
                for p in (path,path[::-1]):
                    occupied=set(p);tip=p[-1];earlier=occupied-{tip}
                    for axis in range(9):
                        v=tip^(1<<axis)
                        if v in occupied or any((v^(1<<j)) in earlier for j in range(9)):continue
                        child=p+[v];k=word(child);next_paths[k]=child;reached[target].add(k)
                        if k not in archive:
                            fresh[k]=child
                            if target==192:
                                (HERE/"longer-snake.json").write_text(json.dumps(dict(path=child))+"\n")
            if not next_paths:break
            current=list(next_paths.values());best=target
        hi[best]+=1
    result=dict(censuses=censuses,parents=len(seen),maxima=dict(hi),reached={n:len(s) for n,s in reached.items()},
                fresh_extensions=list(fresh.values()))
    (HERE/"recovered-190.json").write_text(json.dumps(result,separators=(",",":"))+"\n")
    print(result["censuses"],result["maxima"],result["reached"],flush=True)


if __name__=="__main__":run()
