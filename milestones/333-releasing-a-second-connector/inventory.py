"""Connect the threshold claims to the replayed clauses and the ordered paths."""
from hashlib import sha256
from itertools import groupby
from free import HERE, PREVIOUS, read, save

records = read(HERE/'results.json')
audit = read(PREVIOUS/'target/coverage.json')
parent = read(PREVIOUS/'archive/witness-191-5f011d52cdb6.json')['vertices']
parts = [list(g) for _,g in groupby(parent,lambda v:v>>8)]
old = set(v for v in parent if v>=256)
logs = [p for p in (HERE/'runs').glob('*.log')
        if p.with_suffix('.json').exists() and '--replay' in read(p.with_suffix('.json'))['arguments']]
proofs = {}
witnesses = {}
for r in records:
    if r['status']=='excluded':
        proof = HERE/'proofs'/r['proof']
        assert r['replay'].startswith('VERIFIED UNSAT')
        line = r['cnf_sha256']+' '+r['replay']
        log = next(f for f in logs if line in f.read_text())
        assert r['extensions']==[42] and r['maximum_archive_far_omissions'] is None
        assert not r['square_residual']
        proofs[proof.name] = dict(compressed_sha256=sha256(proof.read_bytes()).hexdigest(),
            bytes=proof.stat().st_size, ids=r['ids'], minimum=r['minimum'],
            required=r.get('retained_connector',[]),replay_log=log.relative_to(HERE).as_posix())
    if r['status']=='witness':
        p = read(HERE/r['file'])['vertices']
        opposite = set(p)-set(range(256))
        kept = [k for k in (1,3,5) if set(parts[k])<=opposite]
        witnesses[r['file']] = dict(edges=len(p)-1,id=r['long_index'],intact=kept,
                    removed=sorted(old-opposite),inserted=sorted(opposite-old))
assert set(proofs)=={p.name for p in (HERE/'proofs').glob('*.gz')}
for name in ('witness-185-c3074ed20a.json','witness-185-ba61c8b1d9.json'):
    item = read(PREVIOUS/'surgery'/name)
    p = item['vertices']
    assert all(((a^p[j]).bit_count()==1)==(j==k+1) for k,a in enumerate(p)
               for j in range(k+1,len(p)))
    assert len(set(p))==len(p)==186 and set(parts[1]+parts[3])<=set(p)
    witnesses['../'+PREVIOUS.name+'/surgery/'+name] = dict(
        id=item['long_index'],edges=185,intact=[1,3],removed=sorted(old-set(p)),
        inserted=sorted(set(p)-set(range(256))-old))
for i in (563,565):
    for required,bound in [([],187),(parts[1],185),(parts[3],187)]:
        assert any(i in p['ids'] and p['minimum']==bound+1 and p['required']==required
                   for p in proofs.values())
        assert any(w['id']==i and w['edges']==bound and not set(required).intersection(w['removed'])
                   for w in witnesses.values())
assert any(p['ids']==[408] and p['minimum']==188 and p['required']==[257] for p in proofs.values())
assert any(w['id']==408 and w['edges']==187 for w in witnesses.values())
assert any(g['extensions']==[42] and g['maxima_upper_bounds']['378']==187 for g in audit['placement_groups'])
save(HERE/'inventory.json',dict(proofs=proofs,witnesses=witnesses))
print(len(proofs),sum(r['bytes'] for r in proofs.values()),len(witnesses))
