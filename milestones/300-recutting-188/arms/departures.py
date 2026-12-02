"""Enumerate missing local words whose two one-edge truncations occur in the donor bank."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
from arms import HERE, ROUND, old, vertices


def word(steps):
    table={}
    return bytes(table.setdefault(a,len(table)) for a in steps)


def run(k):
    donors=old.read(ROUND.parents[1]/"work/bank9.json")
    have={}
    for i,row in enumerate(donors):
        p=row["vertex_sequence"]
        steps=[(x^y).bit_length()-1 for x,y in zip(p,p[1:])]
        for n in (k-1,k):
            found=have.setdefault(n,{})
            for j in range(len(steps)-n+1):
                forward=steps[j:j+n]
                for rev in (0,1):
                    pattern=word(forward[::-1] if rev else forward)
                    found.setdefault(pattern,(i,j,rev))
    candidates={}
    for left in have[k-1]:
        for j in range(min(max(left)+2,9)):
            w=left+bytes([j]);right=word(w[1:])
            if w in have[k] or right not in have[k-1]:continue
            q=vertices(w)
            # The two inherited truncations are induced. Only the endpoints can cause a failure.
            if q[-1].bit_count()<=1:continue
            key=min(w,word(w[::-1]))
            if w!=key:continue
            old.valid(q,9)
            candidates[key]=dict(word=''.join(map(str,key)),left=have[k-1][left],right=have[k-1][right],
                                 dimensions=max(w)+1,tip_distance=q[-1].bit_count())
    summary=dict(window=k,donors=len(donors),known_directed={n:len(v) for n,v in have.items()},
                 missing_shapes=len(candidates),by_tip_distance=dict(Counter(v["tip_distance"] for v in candidates.values())),
                 patterns=list(candidates.values()))
    old.save(HERE/f"departures-{k}.json",summary)
    print(k,len(candidates),summary["by_tip_distance"],flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("length",type=int,nargs="+")
    for k in p.parse_args().length:run(k)
