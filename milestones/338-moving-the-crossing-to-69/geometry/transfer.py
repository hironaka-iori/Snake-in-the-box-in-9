"""Complete opposite sets close to each marked 184-edge path or its reflected image."""
from collections import Counter
from hashlib import sha256
import json
import sys
from partner_masks import reflect
from verify import HERE,ROUND,M,read,native,verify_path

sys.path.insert(0,str(M/'334-rebuilding-all-long-returns/near'))
from repair import solve


def main():
    rows,groups,paths=native()
    labels={frozenset(r['native']):i for i,r in rows.items()}
    cases=[]
    for name in ('witness-184-44c8d7c0534c.json','witness-184-d2e2012fedaf.json'):
        old=verify_path(ROUND/name,rows,labels)
        for mirrored in (False,True):
            far=set(map(reflect,old['far'])) if mirrored else old['far']
            assert len(far)==86
            retained=[]
            counts=Counter()
            examples={}
            for i,row in rows.items():
                ports={256+v for pair in row['pairs'][2:] for v in pair}
                orders,meta=solve(row['native'],ports,far,2,184)
                counts.update(meta)
                if not orders:
                    continue
                retained.append(dict(id=i,count=len(orders),maximum=max(map(len,orders))-1))
                for p in orders:
                    key=sha256(','.join(map(str,p)).encode('ascii')).hexdigest()[:12]
                    filename='near-'+str(len(p)-1)+'-'+key+'.json'
                    record=dict(edges=len(p)-1,vertices=p,index34=i)
                    f=HERE/filename
                    f.write_text(json.dumps(record,separators=(',',':'))+'\n')
                    checked=verify_path(f,rows,labels,i)
                    deleted=sorted(far-checked['far'])
                    assert len(deleted)<=2
                    examples[filename]=dict(id=i,deleted=deleted,added=sorted(checked['far']-far),
                                            checked_pairs=checked['checked_pairs'])
            cases.append(dict(parent=name,reflected=mirrored,placements=len(rows),statistics=dict(counts),
                              retained=retained,examples=examples))
            print(name,mirrored,counts,retained)
    (HERE/'transfers.json').write_text(json.dumps(cases,indent=1)+'\n')


if __name__=='__main__':
    main()
