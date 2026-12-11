"""Recover the complete native geometry of the three retained donor runs."""
from collections import Counter
from itertools import groupby
import gzip
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
sys.path.insert(0,str(M/'326-rebuilding-two-connectors/audit'))
import native

SOURCE=M/'327-releasing-a-tip-for-two-returns/nearby/matches.json'
PARENT=native.read(SOURCE)['near190']['maxima']['any']['ordered_vertices']
RUNS=[list(g) for h,g in groupby(PARENT,lambda v:v>>8) if h==0]
assert [len(q) for q in RUNS]==[35,48,14]


def verify(p):
    return (len(p)==len(set(p)) and
            all(((p[i]^p[j]).bit_count()==1)==(j==i+1) for j in range(len(p)) for i in range(j)))


def retained(r,q):
    return any(r[i:i+len(q)] in (q,q[::-1]) for i in range(len(r)-len(q)+1))


def intact(p):
    parts=[list(g) for _,g in groupby(p,lambda v:v>>8)]
    return (any(retained(r,RUNS[1]) for r in parts) and
            all(any(retained(r,q) for r in parts[1:-1]) for q in [RUNS[0],RUNS[2]]))


def repair(p,a,b):
    if b in p:
        yield 'already intact',p
        return
    if b==129 and 133 in p:
        if p[0]!=133:
            p=p[::-1]
        assert p[0]==133
        j=p.index(a+256)
        if p[j+1:j+2]==[a]:
            if b+256 in p:
                assert p[:5]==[133,389,385,257,1]
                yield 'absorb singleton / both mirrors',[389,133,129]+p[4:]
            else:
                yield 'absorb singleton / one mirror',p[:j][::-1]+[b]+p[j+1:]
        return
    j=p.index(a)
    if p[j+1:j+2]!=[a+256]:
        p=p[::-1]
        j=p.index(a)
    assert p[j+1]==a+256
    if b+256 in p:
        assert p[j+2]==b+256
        yield 'crossing corner',p[:j+1]+[b]+p[j+2:]
    elif j+2==len(p):
        yield 'extend terminal mirror',p[:j+1]+[b,b+256]
    else:
        d=p[j+2]^a^b
        if d not in p:
            yield 'square detour',p[:j+1]+[b,b+256,d]+p[j+2:]
        elif p[j+3:j+4]==[d]:
            yield 'square exchange',p[:j+1]+[b,b+256]+p[j+3:]


def main():
    summary={}
    records=[]
    examples={}
    cases=[('intact',None,None)]+[(str(RUNS[i][k]),i,k) for i in [0,2] for k in [0,-1]]
    for name,which,end in cases:
        runs=RUNS.copy()
        if which is not None:
            b=runs[which][end]
            runs[which]=runs[which][1:] if end==0 else runs[which][:-1]
            a=runs[which][end]
        fixed=set().union(*runs)
        interior=set().union(*(r[1:-1] for r in runs))
        extras=sorted(v for v in native.ALL-fixed if native.N[v].isdisjoint(interior))
        rows=[]
        for mask in range(1<<len(extras)):
            add=[v for k,v in enumerate(extras) if mask>>k&1]
            parts=native.components(fixed|set(add))
            counts=Counter()
            kinds=Counter()
            orders=[]
            for r,left,right in native.orders(parts):
                status,joins=native.realise(r,left,right)
                assert status=='realised'
                p=[r[0][0]+256] if left else []
                for j,comp in enumerate(r):
                    p.extend(comp)
                    if j in joins:
                        p.extend(x+256 for x in joins[j])
                if right:
                    p.append(r[-1][-1]+256)
                counts[2*(len(parts)-1)+int(left)+int(right)]+=1
                mode=None
                if name!='intact':
                    for label,q in repair(p,a,b):
                        if verify(q) and intact(q):
                            mode=label
                            kinds[mode]+=1
                            examples.setdefault((name,label),dict(before=p,after=q))
                            break
                    if b==129 and b not in p and 133 in p:
                        pp=p if p[0]==133 else p[::-1]
                        j=pp.index(a+256)
                        towards=pp[j+1:j+2]==[a]
                        assert towards == bool(mode)
                        if towards and all(v>=256 for v in pp[1:j]):
                            alternative=[133,389,385]+pp[j:]
                            if verify(alternative):
                                tag,after=next(repair(alternative,a,b))
                                assert verify(after) and intact(after)
                                examples.setdefault((name,tag),dict(before=alternative,after=after))
                orders.append(dict(ends=[(s[0],s[-1]) for s in r],far_start=left,
                                   far_end=right,opposite_connectors=joins,restoration=mode))
            rows.append(dict(add=add,extra_components=[c for c in parts if len(c)<3],
                             native_ends=[[q[0],q[-1]] for q in parts],crossing_counts=counts,
                             restored_samples=kinds))
            records.append(dict(case=name,add=add,orders=orders))
        summary[name]=dict(candidate_sites=extras,geometries=rows)
    (HERE/'masks.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='utf8',newline='\n')
    (HERE/'ordered-joins.json.gz').write_bytes(gzip.compress(
        (json.dumps(records,separators=(',',':'))+'\n').encode(),mtime=0))
    ex=[dict(omitted=int(name),transfer=label,**rec) for (name,label),rec in examples.items()]
    (HERE/'restorations.json').write_text(json.dumps(ex,separators=(',',':'))+'\n',
                                        encoding='utf8',newline='\n')
    print({k:[dict(x['crossing_counts']) for x in v['geometries']] for k,v in summary.items()})


if __name__=='__main__':
    main()
