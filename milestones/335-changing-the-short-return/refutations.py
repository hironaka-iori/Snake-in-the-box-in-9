"""Publish and replay proof additions for the short-return decisions."""
from argparse import ArgumentParser
from datetime import datetime, timezone
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location
from tempfile import TemporaryDirectory
import re
import shutil
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'334-rebuilding-all-long-returns'))
from search import read, save, dynamic_cut, encode

# The shared model already loaded another milestone's module named compact.
spec=spec_from_file_location('proof334',HERE.parent/'334-rebuilding-all-long-returns/compact.py')
compact=module_from_spec(spec)
spec.loader.exec_module(compact)


def formula(row,cnf):
    from families import choices
    candidates=choices(row['ids'],row['extensions'])
    f,x,selectors,_=encode(candidates,row['minimum'])
    for ring in row['cycle_cuts']:
        dynamic_cut(f,x,candidates,selectors,ring)
    assert f.save(cnf)==row['cnf_sha256']


def main(folder,build):
    parser=ArgumentParser()
    parser.add_argument('--until',default='23:59:59')
    parser.add_argument('--replay',action='store_true')
    parser.add_argument('--count',type=int,default=1000)
    parser.add_argument('--offset',type=int,default=0)
    args=parser.parse_args()
    ledger=folder/'compact.json'
    inventory=read(ledger) if ledger.exists() else {}
    directory=folder/'certificates'
    directory.mkdir(exist_ok=True)
    compact.formula=build
    cases=[r for r in read(folder/'results.json') if r['status']=='excluded'
           and (args.replay or r['proof'] not in inventory)]
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        for row in cases[args.offset:args.offset+args.count]:
            if datetime.now(timezone.utc).strftime('%H:%M:%S')>=args.until:
                break
            key=row['proof']
            proof=directory/(row['cnf_sha256']+'.drup.xz')
            if args.replay:
                assert compact.digest(proof)==inventory[key]['sha256']
                print(proof.name,compact.verify(work,proof,row),flush=True)
                continue
            assert row['replay'].startswith('VERIFIED UNSAT')
            pending=work/'plain.drup.xz'
            n=compact.compress(folder/'proofs'/key,pending)
            assert n==int(re.search(r'additions=(\d+)',row['replay'])[1])
            receipt=compact.verify(work,pending,row)
            shutil.copyfile(pending,proof)
            inventory[key]=dict(file=proof.name,bytes=proof.stat().st_size,
                additions=n,sha256=compact.digest(proof),receipt=receipt,
                checker_sha256=compact.digest(compact.CHECKER))
            save(ledger,inventory)
            print(proof.name,n,receipt,flush=True)


if __name__=='__main__':
    main(HERE,formula)
