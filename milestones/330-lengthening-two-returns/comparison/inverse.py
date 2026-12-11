"""Recover every parent obtained by reversing the specified local optimum moves."""
import json
from collections import Counter
from itertools import groupby
from alignment import HERE,inputs,shape,facets


def valid(p):
    return len(p)==len(set(p)) and all(((v^w).bit_count()==1)==(j-i==1)
            for j,w in enumerate(p) for i,v in enumerate(p[:j]))


def candidates(target,n):
    for f in facets(target,n):
        axis=f['axis']
        groups=f['runs']
        segment=groups[f['change']]
        start=sum(len(s) for s in groups[:f['change']])
        meta=dict(axis=axis,side=f['side'],target_return=f['change'])
        if len(segment)>=3:
            for left,y in [(True,segment[0]),(False,segment[-1])]:
                i=start if left else start+len(segment)-1
                x=target[i+1 if left else i-1]
                far=x^(1<<axis)
                changed=target[:i]+[far]+target[i+1:]
                for end in (0,-1):
                    removed=target[end]
                    if (removed>>axis)&1==f['side']:
                        continue
                    p=changed[1:] if end==0 else changed[:-1]
                    # The mirror of the new native tip x must still connect to
                    # the old mirror of y, so the latter cannot be deleted.
                    if removed==(y^(1<<axis)) or not valid(p):
                        continue
                    qr=[list(g) for _,g in groupby(p,lambda v:(v>>axis)&1)]
                    interiors={frozenset(s) for s in qr[1:-1]}
                    if frozenset(set(segment)-{y}) not in interiors:
                        continue
                    if not any(frozenset(groups[h]) in interiors for h in f['internal']):
                        continue
                    yield p,dict(**meta,mode='one',old_end=removed,target_tip=y,parent_tip=x)
        for i in range(len(segment)-4):
            a,*_,b=segment[i:i+5]
            delta=a^b
            if delta.bit_count()!=2:
                continue
            for j in range(n):
                if not ((delta>>j)&1):
                    continue
                x=a^(1<<j)
                t=start+i
                p=target[:t+1]+[x]+target[t+4:]
                if valid(p):
                    yield p,dict(**meta,mode='two',far_occupation_fixed=True,
                                 target_segment=segment[i:i+5],parent_interior=x)


out={}
for n in (6,7,8):
    sources,targets=inputs(n)
    rows=[]
    for _,(name,p) in targets.items():
        for q,info in candidates(p,n):
            key=shape(q)
            rows.append(dict(target=name,**info,parent_word=key.hex(),in_source_bank=key in sources,
                             parent=q))
    out[str(n)]=rows
    print(n,Counter((r['mode'],r['in_source_bank']) for r in rows),
          {k:len({r['parent_word'] for r in rows if r['mode']==k}) for k in ('one','two')})
(HERE/'inverse-moves.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
