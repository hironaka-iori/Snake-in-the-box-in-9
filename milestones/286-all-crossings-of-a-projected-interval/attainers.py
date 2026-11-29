"""Compare explicit lifts by the canonical coordinate-flip sequence, including reversal."""
import json
from project import HERE, inputs, save, verify
from overlap import literal_isometry, normal, transitions

def shape(p):
    w=transitions(p)
    return min(normal(w),normal(w[::-1]))

if __name__=="__main__":
    archive={shape(p):(tag,p) for tag,dim,p in inputs() if tag.startswith("191-")}
    result=json.loads((HERE/"projection-results.json").read_bytes())["rows"]
    found={}
    for tag,row in result.items():
        for axis,r in row.items():
            if r["maximum"]!=191 or "path" not in r:continue
            p=r["path"]
            verify(p)
            k=shape(p)
            old=archive.get(k)
            if old: assert literal_isometry(p,old[1])
            d=found.setdefault(k.hex(),dict(matching_archive=old[0] if old else None,donor=tag,axis=int(axis),occurrences=0))
            d["occurrences"]+=1
    save(HERE/"attaining-shapes.json",found)
    print(len(found),"shapes,",sum(r["matching_archive"] is None for r in found.values()),"outside bank,",sum(r["occurrences"] for r in found.values()),"labelled witnesses")
