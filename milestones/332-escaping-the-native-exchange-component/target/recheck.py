"""Regenerate a saved clause set, or verify a saved ordered witness independently."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import groupby
from pathlib import Path
from tempfile import TemporaryDirectory
from decision import add_archive_bound,add_square_residual
from model import HERE,catalogue,dynamic_cut,encode,read,rebuild

ap=ArgumentParser()
ap.add_argument('digest_or_witness')
a=ap.parse_args()
if a.digest_or_witness.endswith('.json'):
    item=read(HERE/a.digest_or_witness)
    p=item['vertices']
    assert len(set(p))==len(p)==item['edges']+1 and all(0<=v<512 for v in p)
    edges={(v,w) for v in set(p) for w in set(p) if w>v and (v^w).bit_count()==1}
    assert edges=={tuple(sorted((v,w))) for v,w in zip(p,p[1:])}
    r,=catalogue([item['long_index']],item['extensions'])
    assert {v for v in p if v<256}==r['native']
    pieces=[list(g) for _,g in groupby(p,lambda v:v>>8)]
    internal={tuple(sorted((s[0],s[-1]))) for s in pieces[1:-1] if s[0]<256}
    assert set(r['pairs'][2:])<=internal
    print('verified',item['edges'],'edges,',len(p)*(len(p)-1)//2,'pairs, both nonterminal native returns')
else:
    digest=a.digest_or_witness
    r,=[s for s in read(HERE/'results.json') if s.get('cnf_sha256')==digest and s['status']=='excluded']
    rows=catalogue(r['ids'],r['extensions'])
    f,x,selectors,_=encode(rows,r['minimum'])
    if r['maximum_archive_far_omissions'] is not None:
        add_archive_bound(f,x,r['maximum_archive_far_omissions'])
    if r.get('square_residual'):
        add_square_residual(f,x,rows)
    for ring in r['cycle_cuts']:
        dynamic_cut(f,x,rows,selectors,ring)
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        cnf=work/'source.cnf'
        assert f.save(cnf)==digest
        checker,_=rebuild.masks.compilers(work)
        print(rebuild.masks.p.check_proof(cnf,HERE/'proofs'/r['proof'],checker))
