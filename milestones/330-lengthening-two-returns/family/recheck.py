"""Regenerate and replay one final clause set named by its SHA-256 digest."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import json
from campaign import catalogue
from decision import HERE,add_ring,encode,rebuild

ap=ArgumentParser()
ap.add_argument('digest')
a=ap.parse_args()
rows,_=catalogue()
results=json.loads((HERE/'results.json').read_bytes())
case,=[r for r in results if r.get('cnf_sha256')==a.digest and r['status']=='excluded']
selected=[r for r in rows if r['id'] in case['ids']]
if case.get('relaxation'):
    from compartment import prepare
    f,x,fixed,_=prepare(selected,case['minimum'])
else:
    f,x,fixed,_=encode(selected,'records-any',case['minimum'],case['colour'],case['component_cuts'])
for ring in case['cycle_cuts']:
    add_ring(f,x,fixed,ring)
with TemporaryDirectory() as tmp:
    work=Path(tmp)
    cnf=work/'source.cnf'
    assert f.save(cnf)==a.digest
    checker,_=rebuild.masks.compilers(work)
    print(rebuild.masks.p.check_proof(cnf,HERE/'proofs'/case['proof'],checker))
