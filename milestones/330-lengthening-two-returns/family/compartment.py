"""Relax the long return to a nonterminal path of at most 35 edges on its 59 sites."""
import json
from decision import BEFORE,G,interval
from reconnect import formula


def prepare(rows,minimum):
    source=json.loads((BEFORE/'short-return-73.json').read_bytes())
    short=source['groups']['13'][0]['vertices']
    stable=set(short).union(source['fixed_runs']['0'],source['fixed_runs']['6'])
    available={v for v in range(256) if v not in stable
               and all(w not in stable for w in interval.N[v])}
    assert len(available)==59
    assert all((r['native']-stable)<=available for r in rows)
    fixed=stable|{256+short[0],256+short[-1]}
    banned=set(range(256))-stable-available
    need=minimum-(minimum%2==0)
    f,x=formula(fixed,need,0,[],banned)
    # The two maintained components attach at least once each.
    for k in ('0','6'):
        p=source['fixed_runs'][k]
        f.clauses.append([x[w+256] for w in [p[0],p[-1]] if w+256 in x])
    # Any nonterminal connected long return has two crossings. Here multiple
    # native components in the compartment are allowed as a relaxation.
    crossing=[]
    for v in sorted(available & x.keys()):
        d=len(fixed.intersection(interval.N[v]))
        adjacent=[x[w] for w in interval.N[v] if w in x]
        G.bounds(f,adjacent,2-d,len(adjacent),[-x[v]])
        if v+256 in x:
            z=f.variable()
            f.clauses.extend([[-z,x[v]],[-z,x[v+256]],[-x[v],-x[v+256],z]])
            crossing.append(z)
    f.exactly(crossing,2)
    # A long arm of at most 35 edges has at most 18 vertices of either parity.
    for q in (0,1):
        near=[x[v] for v in sorted(available & x.keys()) if v.bit_count()%2==q]
        f.at_most(near,18)
    far=[z for v,z in x.items() if v>=256]
    far_min=minimum+1-len(fixed)-36
    f.at_most([-z for z in far],len(far)-far_min)
    all_lits=list(x.values())
    f.at_most([-z for z in all_lits],len(all_lits)-(minimum+1-len(fixed)))
    for q in (0,1):
        side=[z for v,z in x.items() if v>=256 and v.bit_count()%2==q]
        required=(need+1)//2-18-sum(v.bit_count()%2==q for v in fixed)
        f.at_most([-z for z in side],len(side)-required)
    return f,x,fixed,dict(relaxation='long arm of at most 35 edges',compartment=sorted(available),
                          fixed_native=sorted(stable),known_native_states=len(rows))
