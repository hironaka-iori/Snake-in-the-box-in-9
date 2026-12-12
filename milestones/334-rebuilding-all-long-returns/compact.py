"""Publish the RUP additions from the independently checked LRAT refutations."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
from datetime import datetime,timezone
import gzip
import lzma
import re
import shutil
import subprocess
from search import HERE, M, catalogue, dynamic_cut, encode, read, save

CHECKER = M.parent/'work/share-wheels/drat-trim.exe'


def digest(path):
    with path.open('rb') as f:
        h=sha256()
        for block in iter(lambda:f.read(1024*1024),b''):
            h.update(block)
    return h.hexdigest()


def formula(row,cnf):
    candidates=catalogue(row['ids'],row['extensions'])
    if row.get('native_endpoints'):
        from endpoints import pinned
        f,x,selectors,_=pinned(candidates,row['minimum'],ends=row['native_endpoints'])
    else:
        f,x,selectors,_=encode(candidates,row['minimum'])
    for ring in row['cycle_cuts']:
        dynamic_cut(f,x,candidates,selectors,ring)
    assert f.save(cnf)==row['cnf_sha256']


def compress(source,dest):
    count=0
    active={}
    with gzip.open(source,'rb') as inp, lzma.open(dest,'wb',preset=3) as out:
        for line in inp:
            fields=line.split(None,1)
            if len(fields)<2:
                continue
            if fields[1].startswith(b'd'):
                for key in fields[1].split()[1:-1]:
                    clause=active.pop(key,None)
                    if clause is not None:
                        out.write(b'd '+clause)
                continue
            # Keep the literal sequence through its first zero, dropping the ID and hints.
            clause=fields[1].split(b' 0 ',1)[0]
            if fields[1].startswith(b'0 '):
                record=b'0\n'
            else:
                assert b' 0 ' in fields[1]
                record=clause+b' 0\n'
            active[fields[0]]=record
            out.write(record)
            count+=1
    return count


def verify(work,proof,row):
    cnf=work/'input.cnf'
    formula(row,cnf)
    raw=work/'plain.drup'
    with lzma.open(proof,'rb') as inp, raw.open('wb') as out:
        shutil.copyfileobj(inp,out)
    log=work/'confirmation.log'
    with log.open('wb') as output:
        done=subprocess.run([str(CHECKER),str(cnf),str(raw),'-I','-U','-w'],stdout=output,
                            stderr=subprocess.STDOUT,timeout=140)
    lines=log.read_bytes().replace(b'\r',b'\n').splitlines()
    assert done.returncode==0 and b's VERIFIED' in lines, (done.returncode,lines[-8:])
    return [s.decode('ascii') for s in lines if b'RAT lemmas' in s or b's VERIFIED'==s]


def main():
    ap=ArgumentParser()
    ap.add_argument('--count',type=int,default=100)
    ap.add_argument('--until',default='23:59:59')
    ap.add_argument('--replay',action='store_true')
    args=ap.parse_args()
    ledger=HERE/'compact.json'
    inventory=read(ledger) if ledger.exists() else {}
    directory=HERE/'certificates'
    directory.mkdir(exist_ok=True)
    rows=read(HERE/'decisions.json')
    if (HERE/'endpoints.json').exists():
        rows.extend(read(HERE/'endpoints.json'))
    todo=[r for r in rows if r['status']=='excluded'
          and (args.replay or r['proof'] not in inventory)]
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        for row in todo[:args.count]:
            if datetime.now(timezone.utc).strftime('%H:%M:%S')>=args.until:
                break
            start=monotonic()
            assert row['replay'].startswith('VERIFIED UNSAT')
            source=HERE/'proofs'/row['proof']
            proof=directory/(row['cnf_sha256']+'.drup.xz')
            if args.replay:
                assert digest(proof)==inventory[row['proof']]['sha256']
                print(proof.name,verify(work,proof,row),flush=True)
                continue
            pending=work/'proof.drup.xz'
            count=compress(source,pending)
            assert count==int(re.search(r'additions=(\d+)',row['replay'])[1])
            receipt=verify(work,pending,row)
            shutil.copyfile(pending,proof)
            inventory[row['proof']]=dict(file=proof.name,sha256=digest(proof),bytes=proof.stat().st_size,
                additions=count,receipt=receipt,checker_sha256=digest(CHECKER))
            save(ledger,inventory)
            print(row['ids'][0],count,proof.stat().st_size,receipt,round(monotonic()-start,2),flush=True)


if __name__=='__main__':
    main()
