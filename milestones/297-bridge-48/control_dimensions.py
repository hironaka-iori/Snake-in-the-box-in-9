"""Give both bounds for the minimum face dimension of a 96-to-98 repair."""
import json
from collections import defaultdict
from math import comb
from patch_audit import HERE,bank,valid


def dimension(points):
    if not points:return 0
    first=next(iter(points))
    mask=0
    for v in points:mask|=v^first
    return mask.bit_count()


def align(path,window,whole):
    for q in (window,window[::-1]):
        perm={}
        for a,b,c,e in zip(q,q[1:],path,path[1:]):
            i=(a^b).bit_length()-1
            v=c^e
            if perm.setdefault(i,v)!=v:break
        else:
            if len(perm)!=8 or len(set(perm.values()))!=8:continue
            def transform(x):
                z=path[0]
                for i,flip in perm.items():
                    if (x^q[0])>>i&1:z^=flip
                return z
            if list(map(transform,q))==path:yield list(map(transform,whole))


def main():
    paths=bank("controls")
    _,record=paths["q8-98"]
    catalogue=json.loads((HERE/"faces-controls.json").read_bytes())
    half=json.loads((HERE/"face-controls-audit.json").read_bytes())["decisions"]
    assert len(half)==len(catalogue)
    audit=json.loads((HERE/"patch-audit-controls-c2.json").read_bytes())
    assert audit["missing"]==0 and "open" not in audit["status"]
    possible_halves=defaultdict(set)
    for key,r in half.items():
        i,target=map(int,key.split("-"))
        assert target==98
        if r["status"]=="witness":
            for name,axis,side in catalogue[i]:possible_halves[name].add((axis,side))
        else:assert r["status"] in {"capacity","excluded"}
    rows={}
    for line in (HERE/"patches-controls-c2.jsonl").open(encoding="utf8"):
        r=json.loads(line);rows[r["id"]]=r
    result={}
    for name,(d,p) in paths.items():
        if name=="q8-98":continue
        cases=[r for r in rows.values() if r["donor"]==name and r["status"]=="witness"]
        # Each containing Q_(8-c) forces c half-cube successes and binom(c,2) quarter-cube successes.
        lower=8-max(c for c in range(9) if c<=len(possible_halves[name]) and comb(c,2)<=len(cases))
        examples=[record]+[r["path"] for r in cases]
        for i in range(3):examples.extend(align(p,record[i:i+97],record))
        dist=lambda q:dimension(set(q)^set(p))
        q=min(examples,key=lambda s:(dist(s),len(set(s)^set(p))))
        valid(q,d)
        assert len(q)==99 and lower==dist(q),(name,lower,dist(q))
        result[name]=dict(minimum=lower,successful_halves=len(possible_halves[name]),
                          successful_quarters=len(cases),removed=sorted(set(p)-set(q)),
                          added=sorted(set(q)-set(p)),path=q)
    (HERE/"control-dimensions.json").write_text(json.dumps(result,indent=1)+"\n",encoding="utf8")
    print({k:r["minimum"] for k,r in result.items()})


if __name__=="__main__":main()
