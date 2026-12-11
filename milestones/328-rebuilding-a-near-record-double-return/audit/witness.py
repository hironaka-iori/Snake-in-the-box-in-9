"""Check the archived parent and all new ordered paths against all Hamming pairs."""
from collections import defaultdict
from hashlib import sha256
from itertools import groupby
import json
from geometry import HERE, M, PARENT, RUNS, SOURCE, retained


def word(p):
    def oriented(seq):
        axes={}
        return bytes(axes.setdefault(a^b,len(axes)) for a,b in zip(seq,seq[1:]))
    return min(oriented(p),oriented(p[::-1]))


def check(path):
    assert all(type(v) is int and 0<=v<512 for v in path)
    assert len(set(path))==len(path)
    count=0
    for j,b in enumerate(path):
        for i,a in enumerate(path[:j]):
            adjacent=(a^b).bit_count()==1
            if adjacent!=(j==i+1):
                raise ValueError((i,j,a,b,adjacent))
            count+=adjacent
    groups=[list(g) for _,g in groupby(path,lambda v:v>>8)]
    return dict(edges=len(path)-1,distinct=len(set(path)),pairs=len(path)*(len(path)-1)//2,
                adjacent_pairs=count,horizontal_runs=[len(r)-1 for r in groups],
                original_arm=any(retained(r,RUNS[1]) for r in groups),
                original_nonterminal_returns=[any(retained(r,q) for r in groups[1:-1])
                                              for q in [RUNS[0],RUNS[2]]])


def main():
    result=[dict(source=SOURCE.name,entry='near190/maxima/any',**check(PARENT))]
    uses=defaultdict(list)
    for f in sorted(HERE.parent.glob('decisions-*.json')):
        for row in json.loads(f.read_bytes()):
            if row.get('status')=='witness':
                uses[row['file']].append((f.name,row))
    for f in sorted(HERE.parent.glob('witness*.json')):
        doc=json.loads(f.read_bytes())
        p=doc['vertices']
        r=check(p)
        assert r['edges']==doc.get('edges',r['edges'])
        if 'facet_runs' in doc:
            assert r['horizontal_runs']==doc['facet_runs']
        if r['edges']==191:
            bank=json.loads((M.parent/'work/bank9.json').read_bytes())
            shape=word(p)
            r['archived_191_indices']=[i for i,s in enumerate(bank) if word(s['vertex_sequence'])==shape]
        checked=[]
        for ledger,row in uses.pop(f.name,[]):
            assert set(p)>=set(row['required'])|set(row['pins'])
            assert not set(p)&set(row['banned']) and len(p)-1>=row['minimum']
            checked.append(dict(ledger=ledger,minimum=row['minimum'],
                **{k:row[k] for k in ('bank','kind','trim','required_return_crossings','native_key')
                   if k in row}))
        result.append(dict(file=f.name,sha256=sha256(f.read_bytes()).hexdigest(),decisions=checked,**r))
    assert not uses
    (HERE/'witness-checks.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8',newline='\n')
    for r in result:
        print(r.get('file',r.get('entry')),r['edges'],r['pairs'])


if __name__=='__main__':
    main()
