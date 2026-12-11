"""Exact, reduced decision diagrams for the reachable native occupations."""
from functools import lru_cache
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ITERATIONS = HERE.parent/'geometry'/'iterations'
sys.path.insert(0,str(ITERATIONS))
from replay import stored_masks


def family(label, short='all', ids=None):
    data=json.loads(gzip.decompress((ITERATIONS/(label+'.json.gz')).read_bytes()))
    pairs=stored_masks(data)
    kinds=list(dict.fromkeys(b for _,b in pairs))
    fixed=frozenset(v for k,p in data['root_native_runs'].items() if int(k) not in data['movable_runs'] for v in p)
    requested=None if ids is None else set(ids)
    if requested is not None and not requested <= set(range(len(pairs))):
        raise ValueError('State index outside the selected catalogue')
    selected=[]
    for i,(a,b) in enumerate(pairs):
        tag=kinds.index(b)
        if requested is not None and i not in requested:
            continue
        if short not in ('all','changed') and tag!=int(short):
            continue
        if short=='changed' and not tag:
            continue
        ports=frozenset(v for group in data['states'][i]['ports'] for v in group)
        selected.append(dict(id=i,native=a|b|fixed,moving=a|b,short=b,ports=ports))
    if not selected:
        raise ValueError('The state selection is empty')
    return selected


def build(order, supports):
    patterns={sum(1<<i for i,v in enumerate(order) if v in s) for s in supports}
    nodes=[None,None]
    unique={}
    def partition(values,i):
        if not values:
            return 0
        if i==len(order):
            return 1
        lo,hi=[],[]
        for bits in values:
            (hi if bits>>i & 1 else lo).append(bits)
        left,right=partition(lo,i+1),partition(hi,i+1)
        if left==right:
            return left
        key=(i,left,right)
        if key not in unique:
            unique[key]=len(nodes)
            nodes.append(key)
        return unique[key]
    root=partition(sorted(patterns),0)
    return root,nodes,patterns


def diagram(rows):
    supports=[r['native'] for r in rows]
    common=frozenset.intersection(*supports)
    possible=frozenset.union(*supports)
    varying=sorted(possible-common)
    short=frozenset.union(*(r['short'] for r in rows))
    freq={v:sum(v in s for s in supports) for v in varying}
    orders=[varying,sorted(varying,key=lambda v:(v not in short,v)),
            sorted(varying,key=lambda v:(v not in short,min(freq[v],len(rows)-freq[v]),v)),
            sorted(varying,key=lambda v:(v not in short,-min(freq[v],len(rows)-freq[v]),v))]
    candidates=[]
    for order in dict.fromkeys(map(tuple,orders)):
        root,nodes,words=build(order,supports)
        candidates.append((len(nodes),order,root,nodes,words))
    _,order,root,nodes,words=min(candidates,key=lambda r:(r[0],r[1]))
    assert len(words)==len(rows)
    for bits in words:
        current=root
        while current>=2:
            i,lo,hi=nodes[current]
            current=hi if bits>>i & 1 else lo
        assert current==1
    @lru_cache(maxsize=None)
    def count(current,start):
        if current<2:
            return current << (len(order)-start)
        i,lo,hi=nodes[current]
        assert i>=start
        return (count(lo,i+1)+count(hi,i+1)) << (i-start)
    assert count(root,0)==len(rows)
    return dict(order=order,root=root,nodes=nodes,accepted=len(rows))


def negate(lit):
    return not lit if isinstance(lit,bool) else -lit


def constrain(f, x, fixed, graph):
    literals=[False,True]
    def add(*clause):
        if not any(z is True for z in clause):
            f.clauses.append([z for z in clause if z is not False])
    for level,lo,hi in graph['nodes'][2:]:
        s=graph['order'][level]
        v=x.get(s,s in fixed)
        z=f.variable()
        zero,one=literals[lo],literals[hi]
        # z agrees with the child selected by v.
        add(-z,v,zero)
        add(z,v,negate(zero))
        add(-z,negate(v),one)
        add(z,negate(v),negate(one))
        literals.append(z)
    add(literals[graph['root']])


if __name__=='__main__':
    report={}
    for label in ('near190-any','records-any'):
        for short in (['all','0','1','changed'] if label=='near190-any' else ['all','0','1','2','changed']):
            rows=family(label,short)
            d=diagram(rows)
            report[label+'/'+short]=dict(states=len(rows),first_state=rows[0]['id'],
                variable_sites=d['order'],nonterminal_nodes=len(d['nodes'])-2,
                all_catalogued_assignments_accepted=True,accepted_assignments=d['accepted'])
    (HERE/'membership.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print({k:(v['states'],v['nonterminal_nodes']) for k,v in report.items()})
