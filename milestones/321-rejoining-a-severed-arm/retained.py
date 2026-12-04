"""Regrow both ends while retaining Carlson and part of an 81-edge partner."""
from pathlib import Path
import json
from carlson import HERE, check


def main():
    old=json.loads((HERE.parent/'276-partners-of-optimal-arms/endpoint-results.json').read_bytes())
    results={}
    best=0
    for name,entry in old.items():
        base=entry['best']['joined']
        assert len(base)==181 and all(v<256 for v in base[:99])
        check(base)
        for trim in (0,2,4,6,8,10,12,15,18,20):
            seed=base[:len(base)-trim]
            blocked=[0]*512
            def add(v,sign):
                blocked[v]+=sign
                for i in range(9):
                    blocked[v^(1<<i)]+=sign
            for v in seed:
                add(v,1)
            left=[]
            right=[]
            seen=0
            local=0
            witness=None
            cap=15000
            def visit(left_phase):
                nonlocal seen,local,witness
                if seen>=cap:
                    return
                seen+=1
                n=len(left)+len(seed)+len(right)-1
                if n>local:
                    local=n
                    witness=left[::-1]+seed+right
                if left_phase:
                    visit(False)
                arm=left if left_phase else right
                tip=arm[-1] if arm else seed[0 if left_phase else -1]
                for i in range(9):
                    x=tip^(1<<i)
                    if blocked[x]==1:
                        arm.append(x)
                        add(x,1)
                        visit(left_phase)
                        add(x,-1)
                        arm.pop()
            visit(True)
            check(witness)
            assert any(witness[i:i+99]==base[:99] for i in range(len(witness)-98))
            row=dict(edges=local,states=seen,complete=seen<cap)
            if local>best:
                row['path']=witness
                best=local
            results[name+'-'+str(trim)]=row
    (HERE/'retained-witnesses.json').write_text(json.dumps(results,separators=(',',':'))+'\n')
    print('Best',best,[(k,r['edges']) for k,r in results.items() if 'path' in r])

if __name__=='__main__':
    main()
