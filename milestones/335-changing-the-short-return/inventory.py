"""Compare native scopes, domains, formula sizes and verified proof coverage."""
from collections import Counter
from argparse import ArgumentParser
from hashlib import sha256
import sys
from families import HERE,PREVIOUS,choices,inputs,read,save
from model import admissible_far

sys.path.insert(0,str(PREVIOUS/'geometry'))
from coverage import opposite_domain,certificate,dimensions

parser=ArgumentParser()
parser.add_argument('--complete',action='store_true')
args=parser.parse_args()
a,b,short,long=inputs()
assert len(short)==11 and len({frozenset(p) for p in short})==11
long_ids=[i for i,p in enumerate(long) if 75 in (p[0],p[-1])]
assert len(long_ids)==38
targets={11*i+k for i in long_ids for k in range(11)}
records=read(HERE/'results.json')
proofs=read(HERE/'compact.json') if (HERE/'compact.json').exists() else {}
upper={}
checked=[]
for r in records:
    if r['status']!='excluded':
        continue
    assert r['extensions']==[42] and r['maximum_archive_far_omissions'] is None
    assert not r['square_residual'] and not r.get('native_endpoints')
    ids=r['ids']
    assert len(set(ids))==len(ids)
    assert [list(divmod(j,11)) for j in ids]==r['long_and_short']
    rows=choices(ids,[42])
    for row in rows:
        assert row['pairs'][:3]==rows[0]['pairs'][:3]
        row['far']=opposite_domain(row['native'],row['pairs'])
        assert row['far']==admissible_far(row)
    nv,nc=dimensions(rows,r['minimum'],r)
    evidence=certificate(r,HERE,proofs)
    if args.complete:
        assert evidence['compact_checked']
    if evidence['compact_checked']:
        cert=proofs[r['proof']]
        assert sha256((HERE/'certificates'/cert['file']).read_bytes()).hexdigest()==cert['sha256']
    checked.append(dict(cnf_sha256=r['cnf_sha256'],variables=nv,clauses=nc,
                        minimum=r['minimum'],placements=r['long_and_short'],**evidence))
    for j in ids:
        upper[j]=min(upper.get(j,512),r['minimum']-1)
missing=[list(divmod(j,11)) for j in sorted(targets) if upper.get(j,512)>=192]
if args.complete:
    assert not missing
counts=Counter(upper.get(j) for j in targets)
rows=[dict(long=i,other_tip=next(v for v in (long[i][0],long[i][-1]) if v!=75),
           upper_by_short=[upper.get(11*i+k) for k in range(11)]) for i in long_ids]
out=dict(results_sha256=sha256((HERE/'results.json').read_bytes()).hexdigest(),
         required_long_tip=75,placements=len(targets),covered=len(targets)-len(missing),
         missing=missing,bounds=rows,checked=checked)
save(HERE/'inventory.json',out)
print(len(checked),counts)
for row in rows:
    if row['long'] in (378,408,563,565):
        print(row)
