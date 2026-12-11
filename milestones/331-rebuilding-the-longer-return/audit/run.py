"""Compile and run the independent recurrence under the existing resource guard."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import subprocess
import sys
from compartments import HERE,audit,component


def work():
    vc=Path('C:/Program Files/Microsoft Visual Studio/2022/Community/VC/Auxiliary/Build/vcvars64.bat')
    with TemporaryDirectory() as directory:
        tmp=Path(directory)
        source=HERE/'continuations.cpp'
        build=tmp/'compile.cmd'
        build.write_text(f'@echo off\ncall "{vc}" >nul\nif errorlevel 1 exit /b 1\n'
                         f'cl /nologo /O2 /EHsc /std:c++20 /Fe:continuations.exe "{source}"\n',
                         encoding='ascii')
        subprocess.run(['cmd.exe','/d','/c',str(build)],cwd=tmp,check=True,timeout=60)
        for size in (18,59):
            sites=component(size)
            row=subprocess.run([str(tmp/'continuations.exe')],cwd=tmp,check=True,
                               input=' '.join(map(str,sites)).encode(),capture_output=True,timeout=180)
            t=tmp/f'out-{size}.txt'
            t.write_bytes(row.stdout)
            result=audit(sites,t)
            result['source_sha256']=sha256(source.read_bytes()).hexdigest()
            result['recurrence_diagnostics']=row.stderr.decode().strip()
            # The certificate gives genuinely different longest supports.
            bank=json.loads(gzip.decompress((HERE.parent/f'maximum-{size}.json.gz').read_bytes()))
            assert len(bank)==len({frozenset(p) for p in bank})==result['undirected_maximisers']
            counts=Counter()
            for p in bank:
                assert len(p)-1==result['maximum_edges'] and len(p)==len(set(p)) and set(p)<=set(sites)
                assert all(((v^w).bit_count()==1)==(j==i+1)
                           for j,w in enumerate(p) for i,v in enumerate(p[:j]))
                counts.update((p[0],p[-1]))
            assert counts=={i:r['directed_count'] for i,r in result['by_start'].items()
                            if r['edges']==result['maximum_edges']}
            (HERE/f'census-{size}.json').write_text(json.dumps(result,indent=1)+'\n')
            print(size,result['maximum_edges'],result['undirected_maximisers'],row.stderr.decode().strip(),flush=True)


if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='worker':
        work()
    else:
        sys.path.insert(0,str(HERE.parents[1]/'242-seed-trade-construction'))
        from guarded import memory_limit,run,snapshot
        memory_limit(256)
        state=snapshot()
        if state['errors'] or state['processes'] or state['free_bytes']<1024**3:
            raise SystemExit(f'Prior to start: {state}')
        log=HERE/'recurrence.log'
        receipt=run([sys.executable,'-B',str(HERE/'run.py'),'worker'],HERE,log,240)
        (HERE/'recurrence-receipt.json').write_text(json.dumps(receipt,indent=1)+'\n')
        print(receipt)
