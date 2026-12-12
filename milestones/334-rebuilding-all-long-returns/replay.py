"""Regenerate a selected interval of the eighty published formulas and replay its proofs."""
from argparse import ArgumentParser
from tempfile import TemporaryDirectory
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location
from search import HERE,read

spec=spec_from_file_location('proof334',HERE/'compact.py')
compact=module_from_spec(spec)
spec.loader.exec_module(compact)
verify,digest=compact.verify,compact.digest

parser=ArgumentParser()
parser.add_argument('--offset',type=int,default=0)
parser.add_argument('--count',type=int,default=10)
args=parser.parse_args()
records=[r for file in ('decisions.json','endpoints.json') for r in read(HERE/file) if r['status']=='excluded']
inventory=read(HERE/'compact.json')
assert len(records)==len(inventory)==80
with TemporaryDirectory() as tmp:
    for r in records[args.offset:args.offset+args.count]:
        cert=inventory[r['proof']]
        proof=HERE/'certificates'/cert['file']
        assert digest(proof)==cert['sha256']
        print(proof.name,verify(Path(tmp),proof,r),flush=True)
