"""Look for two distinct archived shapes related by replacing one corner."""
import json
from patch_audit import HERE,bank,valid


def shape(p):
    def word(q):
        coords={}
        return tuple(coords.setdefault(a^b,len(coords)) for a,b in zip(q,q[1:]))
    return min(word(p),word(p[::-1]))


def main():
    paths=bank("archive")
    lookup={shape(p):name for name,(d,p) in paths.items()}
    assert len(lookup)==131
    for name,(d,p) in paths.items():
        occupied=set(p)
        for i in range(1,len(p)-1):
            a,v,b=p[i-1:i+2]
            w=a^v^b
            if w in occupied:continue
            if {w^(1<<j) for j in range(d)}&occupied!={a,b}:continue
            q=p[:i]+[w]+p[i+1:]
            other=lookup.get(shape(q))
            if not other or other==name:continue
            valid(q,d)
            report=dict(first=name,second_shape=other,first_path=p,second_path=q,
                        changed_index=i,removed=v,added=w,neighbours=[a,b],
                        changing_axes=[j for j in range(d) if (v^w)>>j&1])
            (HERE/"equal-length-switch.json").write_text(json.dumps(report,indent=1)+"\n",encoding="utf8")
            print(name,other,i,v,w,report["changing_axes"]);return
    print("No archived single-corner switch found")


if __name__=="__main__":main()
