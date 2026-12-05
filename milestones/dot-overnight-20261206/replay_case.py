"""Recreate one checked CNF and optionally replay its supplied DRAT proof."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
from overnight import encode

def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('label')
p.add_argument('--proof', type=Path)
p.add_argument('--verifier', type=Path, default=Path('tools/drat-trim/drat-trim'))
p.add_argument('--out',type=Path)
a=p.parse_args()
q={x['label']:x for file in ('priority.json','wider.json','wider-longer.json')
   for x in json.loads(Path(file).read_text())}
results={x['label']:x for x in json.loads(Path('snapshot-summary.json').read_text())['rows']}
receipt=results[a.label]
assert receipt['status']=='certificate_checked'
if Path('cycle-cuts.json').exists():
    cuts=json.loads(Path('cycle-cuts.json').read_text()).get(a.label,[])
else:
    cp=Path('runs')/a.label/'cuts.json'
    cuts=json.loads(cp.read_text()) if cp.exists() else []
assert len(cuts)==receipt['cycle_cuts']
f, ids, _ = encode(q[a.label])
for cycle in cuts:
    f.clause(*(-ids[v] for v in cycle if v in ids))
with tempfile.TemporaryDirectory() as tmp:
    cnf=Path(tmp)/'case.cnf'
    f.write(cnf)
    assert digest(cnf)==receipt['sha256']['case.cnf']
    print('CNF SHA-256 matches receipt.')
    if a.out:
        a.out.write_bytes(cnf.read_bytes())
    if a.proof:
        proof=a.proof
        if proof.suffix=='.gz':
            target=Path(tmp)/'proof.drat'
            target.write_bytes(gzip.decompress(proof.read_bytes()))
            proof=target
        assert digest(proof)==receipt['sha256']['proof.drat']
        check=subprocess.run([str(a.verifier),str(cnf),str(proof)],capture_output=True,text=True,check=True)
        assert 's VERIFIED' in check.stdout
        print('s VERIFIED')
