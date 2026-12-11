"""Certify necessary far-facet changes using placed 191-edge parity supports."""
from collections import defaultdict
from itertools import permutations
import json
from classes import HERE,M,ROUND,read


def mask(xs):
    return sum(1<<x for x in set(xs))


def word(p):
    return [x^y for x,y in zip(p,p[1:])]


def signature(w):
    labels={}
    return bytes(labels.setdefault(x,len(labels)) for x in w)


def references(source,bank):
    bysig=defaultdict(list)
    # These windows find good placements. Each lower bound needs only its displayed placement.
    for i in sorted({0,30,60,90,120,len(source)-65}):
        s=source[i:i+65]
        bysig[signature(word(s))].append(s)
    seen=set()
    for n,row in enumerate(bank):
        for reverse in (False,True):
            path=row['vertex_sequence'][::-1] if reverse else row['vertex_sequence']
            w=word(path)
            for j in range(len(w)-63):
                block=w[j:j+64]
                for dest in bysig.get(signature(block),()):
                    paired=dict(zip(block,word(dest)))
                    axes={1<<k for k in range(9)}
                    for rest in permutations(sorted(axes-set(paired.values()))):
                        mapping=paired|dict(zip(sorted(axes-paired.keys()),rest))
                        perm=tuple(mapping[1<<i] for i in range(9))
                        def move(v):
                            return sum(a for i,a in enumerate(perm) if v>>i&1)
                        shift=dest[0]^move(path[j])
                        key=n,perm,shift
                        if key not in seen:
                            seen.add(key)
                            D=mask(move(x)^shift for x in path)
                            yield D,dict(record=n,axis_images=[x.bit_length()-1 for x in perm],translation=shift)


def blocked(fixed):
    N={v:{v^(1<<i) for i in range(9)} for v in range(512)}
    groups={}
    for v in fixed:
        if v in groups:
            continue
        stack=[v]
        while stack:
            w=stack.pop()
            if w not in groups:
                groups[w]=v
                stack.extend(N[w]&fixed)
    saturated={v for v in fixed if len(N[v]&fixed)==2}
    return {v for v in range(256,512) if v not in fixed and
            (len(N[v]&fixed)>2 or N[v]&saturated or
             len({groups[u] for u in N[v]&fixed})<len(N[v]&fixed))}


def main():
    bank=read(M.parent/'work/bank9.json')
    parity=[mask(v for v in range(512) if v.bit_count()%2==q) for q in range(2)]
    result={}
    for label,row in read(ROUND/'geometry/catalogue.json').items():
        p=row['ordered_vertices']
        high=list(references(p,bank))
        old=set(p)
        far={v for v in p if v>=256}
        for i,m in enumerate(row['moves']):
            A=old-far-{m['removed']}|{m['added']}
            P=set(m['far_ports'])
            forced=blocked(A|P)&far
            S=mask(A|P|(far-forced))
            detail={}
            for T,ceiling in ((191,93),(192,92)):
                witnesses=[]
                for q in range(2):
                    base=(mask(forced)&parity[q]).bit_count()
                    bound=base
                    best=None
                    for D,place in high:
                        overlap=(D&S&parity[q]).bit_count()
                        candidate=base+max(0,overlap-ceiling)
                        if candidate>bound:
                            bound=candidate
                            best=dict(**place,overlap=overlap)
                    witnesses.append(dict(old_far_omissions_at_least=bound,forced=base,placement=best))
                total=sum(r['old_far_omissions_at_least'] for r in witnesses)
                detail[T]=dict(parities=witnesses,far_removed=total,far_added=total+T-len(p)+1)
            result[f'{label}/{i}']=dict(locally_forbidden_old_far_vertices=sorted(forced),bounds=detail)
    (HERE/'far-edits.json').write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='ascii')
    for T in (191,192):
        print(T,{label:[(v['bounds'][T]['far_removed'],v['bounds'][T]['far_added'])
                         for k,v in result.items() if k.startswith(label+'/')]
                 for label in ('near190-any','records-any','near190-initial','records-initial')})


if __name__=='__main__':
    main()
