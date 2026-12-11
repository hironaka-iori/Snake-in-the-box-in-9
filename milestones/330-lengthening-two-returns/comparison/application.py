"""Try the lower-dimensional optimum moves at the returns of all archived Q9 records."""
from collections import Counter
from itertools import groupby
from pathlib import Path
import json
from alignment import HERE,shape


def audit(p):
    assert len(p)==len(set(p))
    assert all(((v^w).bit_count()==1)==(j-i==1)
               for j,w in enumerate(p) for i,v in enumerate(p[:j]))


def scan(records):
    stats=Counter()
    tie_shapes={}
    best={}
    bank={shape(p) for p in records}
    longer={}
    for idx,p in enumerate(records):
        occupied=set(p)
        for axis in range(9):
            mask=1<<axis
            groups=[list(g) for _,g in groupby(p,lambda v:(v&mask)!=0)]
            for i,run in enumerate(groups[1:-1],1):
                side=run[0]&mask
                same=[j for j in range(len(groups)) if groups[j][0]&mask==side and j!=i]
                if len(same)<2 or not any(0<j<len(groups)-1 for j in same):
                    continue
                native={v for v in p if (v&mask)==side}
                before=sum(map(len,groups[:i]))
                for pos,neighbour in [(before,before-1),(before+len(run)-1,before+len(run))]:
                    sign=1 if neighbour>pos else -1
                    following=neighbour+sign
                    if not 0<=following<len(p) or (p[following]&mask)==side:
                        continue
                    x,old,opposite=p[pos],p[neighbour],p[following]
                    y=opposite^mask
                    if y in native or any((y^v).bit_count()==1 for v in native-{x}):
                        continue
                    q=p[:neighbour]+[y]+p[neighbour+1:]
                    word=shape(q)
                    stats['corner placements']+=1
                    if word not in tie_shapes:
                        audit(q)
                        tie_shapes[word]=word in bank
                    for e in (0,-1):
                        u=q[e]
                        if (u&mask)==side:
                            continue
                        for b in range(9):
                            if b==axis:
                                continue
                            v=u^(1<<b)
                            if v in occupied-{old} or v==y:
                                continue
                            if any((v^w).bit_count()==1 and w!=u for w in q):
                                continue
                            w=[v]+q if e==0 else q+[v]
                            audit(w)
                            longer.setdefault(shape(w).hex(),w)
                for k in range(1,len(run)-1):
                    a,x,b=run[k-1:k+2]
                    permitted=native-{x,a,b}
                    for d in range(9):
                        col=1<<d
                        if d==axis or col in (a^x,x^b):
                            continue
                        u,v=a^col,b^col
                        for c in (x,a^b^x):
                            z=c^col
                            inserted={u,z,v}
                            if inserted & native:
                                continue
                            if any(w^1<<j in permitted for w in inserted for j in range(9)):
                                continue
                            far=sorted(w^mask for w in inserted if w^mask in occupied)
                            stats['detour mirrors '+str(len(far))]+=1
                            key=str(len(far))
                            if key not in best:
                                best[key]=dict(record=idx,axis=axis,run=i,old=[a,x,b],new=[a,u,z,v,b],far=far)
                            if not far:
                                q=p[:before+k]+[u,z,v]+p[before+k+1:]
                                audit(q)
                                longer.setdefault(shape(q).hex(),q)
    return dict(records=len(records),counts=stats,corner_shapes=len(tie_shapes),
                archived_corner_shapes=sum(tie_shapes.values()),examples=best,improvements=longer)


if __name__=='__main__':
    p=HERE.parents[2]/'work/bank9.json'
    result=scan([r['vertex_sequence'] for r in json.loads(p.read_bytes())])
    (HERE/'q9-local-moves.json').write_text(json.dumps(result,indent=1)+'\n')
    print({k:v for k,v in result.items() if k not in ['improvements','examples']},
          'longer',len(result['improvements']))
