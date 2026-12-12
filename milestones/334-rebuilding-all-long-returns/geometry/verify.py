"""Compare independent Boolean diagrams for native choice and the generated clauses."""
from collections import Counter
from functools import lru_cache
import gzip
import json
import sys
from transversals import HERE,M,verts

sys.path.insert(0,str(M/'332-escaping-the-native-exchange-component'/'target'))
from model import admissible_far,catalogue

def encode_on_order(S,positions):
    return sum(1<<positions[v] for v in S if v in positions)

def compare(negative,forbidden):
    # A negative term lists sites which must all be absent for one alternative.
    # A forbidden term lists sites which must not all be selected at once.
    nodes={}
    @lru_cache(None)
    def build(kind,terms):
        if not terms:
            return int(kind=='clauses')
        if terms[0]==0:
            return int(kind=='choice')
        lower=min((v&-v) for v in terms)
        without=tuple(sorted({v for v in terms if not v&lower}))
        erase=tuple(sorted({v&~lower for v in terms}))
        low,high=(erase,without) if kind=='choice' else (without,erase)
        a,b=build(kind,low),build(kind,high)
        if a==b:
            return a
        key=(lower.bit_length()-1,a,b)
        return nodes.setdefault(key,len(nodes)+2)
    a=build('choice',tuple(sorted(set(negative))))
    b=build('clauses',tuple(sorted(set(forbidden))))
    assert a==b
    return len(nodes)

def main():
    data=json.loads(gzip.decompress((HERE/'transversals.json.gz').read_bytes()))
    report=[]
    for group in data['groups']:
        rows=catalogue(group['placement_ids'],[42])
        supports=[admissible_far(r) for r in rows]
        possible=set.union(*supports)
        common=set.intersection(*supports)
        assert len(supports)==len({tuple(sorted(s)) for s in supports})
        assert set(range(256))-possible==set(group['common_impossible'])
        assert possible-common==set(group['variable_sites'])
        cuts=[set(c) for c in group['cuts']]
        for c in cuts:
            assert all(not c<=s for s in supports) and all(any(c-{v}<=s for s in supports) for v in c)
        order=sorted(possible-common,key=lambda v:(sum(v in s for s in supports),v))
        pos={v:i for i,v in enumerate(order)}
        nodes=compare([encode_on_order(possible-s,pos) for s in supports],
                      [encode_on_order(c,pos) for c in cuts])
        report.append(dict(tips=group['tips'],native_placements=len(rows),variable_sites=len(order),
                           negative_clauses=len(cuts),diagram_nodes=nodes))
    (HERE/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(len(report),'matching Boolean functions;',sum(g['diagram_nodes'] for g in report),'diagram nodes')

if __name__=='__main__':
    main()
