"""Enumerate every native return in each component left by the two fixed runs."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import gzip
import json
import subprocess
import sys

HERE=Path(__file__).resolve().parent
PREVIOUS=HERE.parent/'329-moving-a-return-port'
sys.path.insert(0,str(PREVIOUS/'geometry/iterations'))
from iterate import reconstruct


def regions():
    d=json.loads(gzip.decompress((PREVIOUS/'geometry/iterations/records-any.json.gz').read_bytes()))
    runs=reconstruct(d,21)
    fixed=set(runs[0]+runs[6])
    neighbours=[{v^1<<b for b in range(8)} for v in range(256)]
    allowed=set(range(256))-fixed-set.union(*(neighbours[v] for v in fixed))
    components=[]
    while allowed:
        todo=[allowed.pop()]
        for v in todo:
            reached=allowed & neighbours[v]
            todo.extend(reached)
            allowed-=reached
        components.append(sorted(todo))
    components.sort(key=len)
    return [runs[0],runs[6]],components


def main():
    fixed,components=regions()
    output=dict(fixed=fixed,regions=[],source_sha256=sha256((HERE/'Census.cpp').read_bytes()).hexdigest())
    vc='C:/Program Files/Microsoft Visual Studio/2022/Community/VC/Auxiliary/Build/vcvars64.bat'
    with TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        command=tmp/'compile.cmd'
        command.write_text(f'@echo off\ncall "{vc}" >nul\nif errorlevel 1 exit /b 1\ncl /nologo /O2 /EHsc /std:c++17 /Fe:census.exe "{HERE/"Census.cpp"}"\n',encoding='ascii')
        subprocess.run(['cmd.exe','/d','/c',str(command)],cwd=tmp,check=True,capture_output=True,timeout=90)
        for sites in components:
            def run(threshold):
                fields=[len(sites),threshold,*sites]
                return subprocess.check_output([str(tmp/'census.exe')],input=(' '.join(map(str,fields))+'\n').encode(),timeout=300)
            lines=run(64).decode().splitlines()
            counts={int(d):int(n) for tag,d,n in (line.split() for line in lines) if tag=='n'}
            longest=max(counts)
            # Only request paths once their exact number is known.
            rows=run(longest).decode().splitlines()
            paths=[list(map(int,s.split()[2:])) for s in rows if s.startswith('p ')]
            assert len(paths)==counts[longest] and len({frozenset(p) for p in paths})==len(paths)
            for p in paths:
                assert len(p)==longest+1 and len(set(p))==len(p)
                assert all(((a^p[j]).bit_count()==1)==(j==i+1) for i,a in enumerate(p) for j in range(i+1,len(p)))
            calls=int(lines[-1].split()[1])
            assert calls==2*sum(counts.values())-len(sites)
            file=f'maximum-{len(sites)}.json.gz'
            (HERE/file).write_bytes(gzip.compress((json.dumps(paths,separators=(',',':'))+'\n').encode(),mtime=0))
            output['regions'].append(dict(sites=sites,counts=counts,longest=longest,ordered_prefixes=calls,
                                          longest_file=file))
            print(len(sites),longest,len(paths),calls,flush=True)
    (HERE/'census.json').write_text(json.dumps(output,indent=2)+'\n',encoding='utf8',newline='\n')


if __name__=='__main__':
    main()
