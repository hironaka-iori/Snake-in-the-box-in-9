"""Retry precisely the saved open unions without regenerating a changing parent bank."""
import argparse
from collections import Counter
from functools import lru_cache
import csv
import gzip
from hashlib import sha256
from io import StringIO
import json
import subprocess
from tempfile import TemporaryDirectory
from pathlib import Path
from zipfile import ZipFile

from run import HERE, ROOT, CSC, normal, valid


def main(args):
    manifest=HERE/(args.input+'.json')
    source=json.loads(manifest.read_bytes())
    rows_file=HERE/(args.input+'-decisions.json.gz')
    raw=rows_file.read_bytes()
    assert sha256(raw).hexdigest()==source['decisions_sha256']
    rows=json.loads(gzip.decompress(raw))
    ids=([int(i) for i in args.ids.split(',')] if args.ids else
         [i for i,r in enumerate(rows) if r[2] in (0,3)])
    assert len(ids)==len(set(ids)) and all(0<=i<len(rows) for i in ids)
    hashes=source['sources_sha256']
    @lru_cache(maxsize=None)
    def load(file,field):
        path=ROOT/file
        data=path.read_bytes();assert sha256(data).hexdigest()==hashes[file]
        if path.suffix=='.zip':
            with ZipFile(path) as archive:data=archive.read(field)
            assert sha256(data).hexdigest()==hashes[file+'!'+field]
            return [list(map(int,row['vertices'].split())) for row in csv.DictReader(StringIO(data.decode()))]
        records=json.loads(data)
        if field=='vertex_sequence':return [r[field] for r in records]
        return [r['path'] for r in records[field]]
    def path(index):
        file,field,i,flip=source['parents'][index]
        q=[v^flip for v in load(file,field)[i]]
        valid(q,9)
        return normal(q) if source['settings']['orientation']=='normal' else q
    domains={}
    for i in ids:
        a,b=rows[i][:2];domains[i]=set(path(a))|set(path(b))
    src=HERE/'Union.cs'
    assert sha256(src.read_bytes()).hexdigest()==source['native_sha256']
    target=source['settings']['target']
    results={}
    with TemporaryDirectory(prefix='snake299-union-retry-') as tmp:
        work=Path(tmp);exe=work/'union.exe';data=work/'domains'
        subprocess.run([CSC,'/nologo','/optimize+','/out:'+str(exe),src],check=True)
        with data.open('w',encoding='ascii') as f:
            for i,s in domains.items():print(i,','.join(map(str,sorted(s))),file=f)
        with subprocess.Popen([exe,data,str(target),str(args.nodes),str(args.seconds)],stdout=subprocess.PIPE,text=True) as proc:
            for line in proc.stdout:
                i,code,n,slack,seq=line.split();i=int(i);assert i not in results
                r=dict(case=i,parents=rows[i][:2],union_size=len(domains[i]),nodes=int(n),root_slack=int(slack),
                       status={'-1':'excluded','0':'open','1':'witness'}[code])
                if code=='1':
                    q=list(map(int,seq.split(',')));valid(q,9)
                    assert len(q)>target and set(q)<=domains[i]
                    r.update(path=q,edges=len(q)-1)
                results[i]=r
            if proc.wait():raise RuntimeError('Union retry failed')
    report=dict(settings=vars(args),source_manifest_sha256=sha256(manifest.read_bytes()).hexdigest(),
                native_sha256=source['native_sha256'],target=target,requested=ids,unvisited=sorted(set(ids)-set(results)),
                results=list(results.values()),statuses=dict(Counter(r['status'] for r in results.values())))
    (HERE/args.output).write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
    print(report['statuses'],len(report['unvisited']),'unvisited',flush=True)


if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--input',default='literal-pilot');a.add_argument('--ids')
    a.add_argument('--nodes',type=int,default=5000000);a.add_argument('--seconds',type=float,default=40)
    a.add_argument('--output',default='literal-retry.json');main(a.parse_args())
