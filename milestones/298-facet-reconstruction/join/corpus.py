"""Index each facet forest of the 190- and 191-edge donor banks."""
import csv,io,json,sys
from functools import lru_cache
from itertools import permutations
from pathlib import Path
from zipfile import ZipFile
from hashlib import sha256

HERE=Path(__file__).resolve().parent
M=HERE.parent.parent
ROOT=M.parent
sys.path.insert(0,str(M/"297-bridge-48"))
from patch_audit import valid


@lru_cache(maxsize=40320)
def mapping(axes):
    table=[0]*256
    for v in range(1,256):
        b=v&-v
        table[v]=table[v-b]|(1<<axes[b.bit_length()-1])
    return bytes(table)


def frame(runs):
    size=max(map(len,runs));best=None
    orientations=[]
    for q in runs:
        if len(q)!=size:continue
        for ray in (q,q[::-1]):
            flips=[(v^w).bit_length()-1 for v,w in zip(ray,ray[1:])]
            fixed=tuple(dict.fromkeys(flips))
            pattern=tuple(fixed.index(a) for a in flips)
            if best is None or pattern<best:best=pattern;orientations=[]
            if pattern==best:orientations.append((ray[0],fixed))
    sites=[v for q in runs for v in q]
    best=None
    for v,fixed in orientations:
        free=sorted(set(range(8))-set(fixed))
        for tail in permutations(free):
            order=fixed+tail;axes=tuple(order.index(j) for j in range(8));tab=mapping(axes)
            key=bytes(sorted(tab[x^v] for x in sites))
            if best is None or key<best:best=key
    return best


def main():
    with ZipFile(ROOT/"work/record_snakes.csv.zip") as f:raw=f.read("snakes_dim9_190.csv")
    assert sha256(raw).hexdigest()==json.loads((M/"244-190-path-construction/results.json").read_bytes())["member_sha256"]
    paths=[("191-"+str(i),r["vertex_sequence"]) for i,r in enumerate(json.loads((ROOT/"work/bank9.json").read_bytes()))]
    paths += [("190-"+str(i),list(map(int,r["vertices"].split()))) for i,r in enumerate(csv.DictReader(io.StringIO(raw.decode("utf8"))))]
    assert len(paths)==1173
    index={};records=[];raw_cache={}
    for name,p in paths:
        valid(p,9)
        for a in range(9):
            bit=1<<a
            for s in (0,1):
                runs=[];new=True
                for w in p:
                    if (w>>a)&1!=s:new=True;continue
                    if new:runs.append([]);new=False
                    runs[-1].append((w&(bit-1))|((w>>(a+1))<<a))
                literal=bytes(sorted(v for q in runs for v in q))
                if literal not in raw_cache:raw_cache[literal]=frame(runs)
                key=raw_cache[literal]
                if key not in index:
                    index[key]=len(records);records.append(dict(points=list(key),sources=[]))
                records[index[key]]["sources"].append([name,a,s])
        if name=="191-130":assert len(index)==1138
    assert sum(len(r["sources"]) for r in records)==1173*18
    (HERE/"extended.json").write_text(json.dumps(records,separators=(",",":"))+"\n",encoding="utf8")
    print(len(paths),len(records),len(raw_cache),flush=True)


if __name__=="__main__":main()
