"""Enumerate the native masks and exhibit bounded local transfers back to 89 edges."""
from collections import Counter
from itertools import groupby
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'326-rebuilding-two-connectors/audit'))
import native

ARM=native.donor()


def classify(w):
    xs=sorted(v for v in native.ALL-set(w) if native.N[v].isdisjoint(w[1:-1]))
    out=[]
    for mask in range(1<<len(xs)):
        s=set(w)|{v for k,v in enumerate(xs) if mask>>k&1}
        parts=native.components(s)
        if sum(len(p)>=3 for p in parts[1:])>=2:
            out.append(parts)
    return xs,out


def induced(p):
    if len(p)!=len(set(p)):
        return False
    pos={v:i for i,v in enumerate(p)}
    for i,v in enumerate(p):
        expected={j for j in (i-1,i+1) if 0<=j<len(p)}
        contacts={pos[w] for k in range(9) if (w:=v^(1<<k)) in pos}
        if contacts!=expected:
            return False
    return True


def restored(p):
    if not induced(p):
        return False
    groups=[list(g) for _,g in groupby(p,lambda v:v>>8)]
    if ARM not in groups and ARM[::-1] not in groups:
        return False
    return sum(q[0]<256 and len(q)>=3 and q not in (ARM,ARM[::-1])
               for q in groups[1:-1])>=2


def arm_repairs(p,a,b):
    if b in p:
        yield 'already retained',p
        return
    if a+256 not in p:
        if p[-1]!=a:
            p=p[::-1]
        assert p[-1]==a
        if b+256 not in p:
            yield 'append native',p+[b]
        elif p.index(b+256)<=1:
            yield 'trim opposite end',p[p.index(b+256)+1:]+[b]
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
        yield 'replace terminal mirror',p[:j+1]+[b]
    else:
        y=p[j+2]
        d=y^a^b
        if d not in p:
            yield 'longer square detour',p[:j+1]+[b,b+256,d]+p[j+2:]
        elif p[j+3:j+4]==[d]:
            yield 'two-step square exchange',p[:j+1]+[b,b+256]+p[j+3:]


def return_repairs(p):
    if 43 not in p:
        yield 'fixed returns',p
        return
    groups=[list(g) for _,g in groupby(p,lambda v:v>>8)]
    r=next(g for g in groups if 43 in g)
    if r[0] in (45,63):
        r=r[::-1]
    if r[-1] not in (45,63) or r[-3:]!=[43,47,r[-1]]:
        return
    s=45^63^r[-1]
    i=p.index(47)
    if p[i+1]!=43:
        p=p[::-1]
        i=p.index(47)
    if len(r)==3:
        replacement=p[:i+1]+[s,s+256]+p[i+3:]
        if induced(replacement):
            yield 'move returned tip',replacement
    elif p[i+1:] in ([43,42,298],) or (len(p)-i==5 and p[i+1:i+4]==[43,42,298]):
        replacement=p[:i+1]+[s,s+256]
        if induced(replacement):
            yield 'shorten returned end',replacement


def try_restore(p,a,b):
    for name,q in return_repairs(p):
        for move,seq in arm_repairs(q,a,b):
            if len(seq)>=len(p)-1 and restored(seq):
                return name,move,seq
    return None


def main():
    report={}
    examples={}
    for label,w,a,b in [('initial',ARM[:-1],27,11),('final',ARM[1:],8,0)]:
        xs,cases=classify(w)
        rows=[]
        totals=Counter()
        for parts in cases:
            fixed=set().union(*parts)
            if b in fixed:
                kind='old arm'
            elif len(native.N[b]&fixed)==1:
                kind='clean missing tip'
            else:
                kind='blocked missing tip'
            totals[kind]+=1
            counts=Counter()
            for runs,left,right in native.orders(parts):
                status,connections=native.realise(runs,left,right)
                if status!='realised':
                    counts['no sample']+=1
                    continue
                path=[runs[0][0]+256] if left else []
                for i,r in enumerate(runs):
                    path+=r
                    if i in connections:
                        path.extend(v+256 for v in connections[i])
                if right:
                    path.append(runs[-1][-1]+256)
                result=try_restore(path,a,b)
                if result:
                    name,move,seq=result
                    key=name+' / '+move
                    counts[key]+=1
                    examples.setdefault((label,key),dict(before=path,after=seq))
                else:
                    counts['no transfer found']+=1
            rows.append(dict(other_runs=parts[1:],native_mask=kind,counts=counts))
        report[label]=dict(core_ends=[w[0],w[-1]],candidate_extra_sites=xs,
                           subsets_examined=1<<len(xs),masks=totals,examples_by_mask=rows)
    formatted=[dict(window=l,transfer=k,**v) for (l,k),v in examples.items()]
    for f,obj in [('transfers.json',report),('transfer-examples.json',formatted)]:
        (HERE/f).write_text(json.dumps(obj,separators=(',',':'))+'\n',encoding='utf8',newline='\n')
    for name,r in report.items():
        print(name,r['masks'],sum((Counter(x['counts']) for x in r['examples_by_mask']),Counter()))


if __name__=='__main__':
    main()
