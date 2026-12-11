"""Audit both unrestricted-completion formulas for the placed 47-, 34- and 12-edge paths."""
import gzip
from hashlib import sha256
import json
from witness import check
from formula_replay import HERE, RUNS, digest, encode


def main():
    groups=[RUNS[1],RUNS[0],RUNS[2][1:]]
    require=set().union(*groups)
    assert [len(q)-1 for q in groups]==[47,34,12] and len(require)==96
    f=HERE.parent/'decisions-32816.json'
    rows=json.loads(f.read_bytes())
    assert len(rows)==2 and {r['colour'] for r in rows}=={0,1}
    receipts=[]
    for r in rows:
        assert set(r['required'])==require and not r['banned'] and not r['pins']
        assert (r['minimum'],r['required_return_crossings'],r['status'],r['cycle_cuts'])==(192,False,'excluded',[])
        formula,_,_=encode(require,set(),192,r['colour'])
        h=digest(formula)
        assert h==r['cnf_sha256']
        proof=sha256()
        with gzip.open(HERE.parent/'proofs'/r['proof'],'rb') as stream:
            while chunk:=stream.read(65536):
                proof.update(chunk)
        assert proof.hexdigest()==r['raw_sha256']
        assert r['replay'].startswith(f'VERIFIED UNSAT variables={formula.count} input_clauses={len(formula.clauses)} ')
        receipts.append(dict(majority=r['colour'],cnf_sha256=h,proof_sha256=proof.hexdigest(),
                             variables=formula.count,clauses=len(formula.clauses)))
    path=HERE.parent/'witness-191-cb120203bd1f.json'
    p=json.loads(path.read_bytes())['vertices']
    verified=check(p)
    assert verified['edges']==191
    intervals=[]
    for q in groups:
        i,=[j for j in range(len(p)-len(q)+1) if p[j:j+len(q)] in (q,q[::-1])]
        intervals.append(dict(edges=len(q)-1,start=i,end=i+len(q)-1,forward=p[i]==q[0],
                              first=p[i],last=p[i+len(q)-1]))
    receipt=dict(segments=groups,threshold=192,proofs=receipts,witness=path.name,
                 vertex_positions_zero_based=intervals,verification=verified)
    (HERE/'containment.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf8',newline='\n')
    print('both digests match',intervals)


if __name__=='__main__':
    main()
