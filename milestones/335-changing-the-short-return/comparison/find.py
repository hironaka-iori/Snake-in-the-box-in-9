"""Find optimum paths obtained after shortening one complete nonterminal native return."""
from collections import Counter
from itertools import groupby,permutations
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
sys.path.insert(0,str(M/'330-lengthening-two-returns/comparison'))
from alignment import inputs,matching,signatures,verified


def parts(p,axis):
    return [list(r) for _,r in groupby(p,lambda v:v>>axis&1)]


def canonical_native(p,n,axis,side):
    runs=[r for r in parts(p,axis) if r[0]>>axis&1==side]
    length=max(map(len,runs))
    native=[v for r in runs for v in r]
    best=None
    for r in runs:
        if len(r)!=length:continue
        for oriented in (r,r[::-1]):
            _,used=signatures(oriented)
            spare=[b for b in range(n) if b not in used and b!=axis]
            for perm in permutations(spare):
                order=used+list(perm)
                table=[sum(((v^oriented[0])>>b&1)<<k for k,b in enumerate(order)) for v in native]
                rep=tuple(sorted(table))
                if best is None or rep<best:best=rep
    return best


def main(n):
    parents,opts=inputs(n)
    opt={name:p for name,p in opts.values()}
    bank={name:p for name,p in parents.values()}
    peak=max(len(p)-1 for p in opt.values())
    best_sets={canonical_native(p,n,a,s) for p in opt.values() for a in range(n) for s in (0,1)}
    rows,_,_=matching(n,opts,parents)
    cases=[]
    cache={}
    for r in rows:
        if r['gain']!=1:continue
        p=bank[r['target']]
        if n!=6 and len(p)-1!=peak-1:continue
        axis=r['target_axis'];side=r['side']
        key=r['target'],axis,side
        if key not in cache:cache[key]=canonical_native(p,n,axis,side)
        if cache[key] in best_sets:continue
        q=[r['shift']^sum((v>>b&1)<<a for b,a in enumerate(r['axes'])) for v in opt[r['source']]]
        s=parts(q,axis);t=parts(p,axis)
        short=s[r['source_run']];long=t[r['target_run']]
        assert len(short)+1==len(long)
        others={frozenset(x) for x in t if x[0]>>axis&1==side and x!=long}
        assert others=={frozenset(x) for x in s if x[0]>>axis&1==side and x!=short}
        cases.append(dict(peak=peak,n=n,source_donor=r['target'],optimum=r['source'],axis=axis,side=side,
                      before=p,after=q,long=long,short=short,other_native=[sorted(x) for x in others],
                      native_count=len(others)+1,outside_ports_fixed=r['outside_ports_fixed'],
                      changed_tips=r['moved_ports'],long_extra=sorted(set(long)-set(short)),
                      short_extra=sorted(set(short)-set(long)),far_lost=sorted(v for v in set(p)-set(q) if v>>axis&1!=side),
                      far_added=sorted(v for v in set(q)-set(p) if v>>axis&1!=side)))
    cases.sort(key=lambda c:(c['native_count']!=4,not c['outside_ports_fixed'],c['changed_tips']!=1,
               len(c['short_extra'])>2,len(c['far_lost']),len(c['short_extra']),-len(c['short'])))
    print(n,len(rows),len(cases), [(r['source_donor'],r['native_count'],r['changed_tips'],r['long_extra'],
             r['short_extra'],len(r['far_lost'])) for r in cases[:3]])
    if cases:
        r=cases[0]
        verified(r['before'],n);verified(r['after'],n)
        (HERE/f'q{n}.json').write_text(json.dumps(r,indent=1)+'\n')
        if n==7:
            trim=next((c for c in cases if not c['short_extra'] and c['changed_tips']==1),None)
            if trim:
                verified(trim['before'],n);verified(trim['after'],n)
                (HERE/'q7-trim.json').write_text(json.dumps(trim,indent=1)+'\n')


if __name__=='__main__':
    for n in (6,7):main(n)
