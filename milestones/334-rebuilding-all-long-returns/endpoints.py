"""Include every isolated native endpoint compatible with the four marked intervals."""
from argparse import ArgumentParser
from collections import defaultdict
from datetime import datetime,timezone
from functools import partial
from pathlib import Path
from itertools import combinations
from tempfile import TemporaryDirectory
from search import HERE,PREV,read,save,catalogue,decision,encode,rebuild
from model import N,G


def classes():
    result=defaultdict(list)
    data=read(PREV/'geometry/classification.json.gz')
    for extension in data['extensions']:
        if not extension['added_to_12']:
            continue
        extra=extension['added_to_12']+extension['added_to_35']
        for row in catalogue(extension['ids'],extra):
            native=row['native']
            free=sorted(v for v in set(range(256))-native if not native.intersection(N[v]))
            assert all(not set(free).intersection(N[v]) for v in free)
            for n in (1,2):
                for ends in combinations(free,n):
                    result[tuple(extra),ends].append(row['id'])
    return result


def pinned(rows,minimum,*,ends):
    formula,x,selectors,stats=encode(rows,minimum)
    for e in ends:
        assert all(e not in r['native'] and not r['native'].intersection(N[e]) for r in rows)
        formula.clauses.append([x[e]] if e in x else [])
        G.bounds(formula,[x[u] for u in N[e] if u in x],1,1,[])
    stats['native_endpoints']=list(ends)
    return formula,x,selectors,stats


def extend(record,ends):
    base=read(HERE/record['file'])
    path=base['vertices']
    for e in ends:
        if path[-1]!=e+256:
            path.reverse()
        assert path[-1]==e+256
        path.append(e)
    assert len(path)>=193 and len(set(path))==len(path)
    assert all(((v^path[j]).bit_count()==1)==(j==i+1)
               for i,v in enumerate(path) for j in range(i+1,len(path)))
    file='extended-'+record['file']
    save(HERE/file,dict(edges=len(path)-1,vertices=path,long_index=base['long_index'],
                        native_endpoints=list(ends),extensions=base['extensions']))
    record['extended_file']=file


def main():
    ap=ArgumentParser()
    ap.add_argument('--until',required=True)
    ap.add_argument('--seconds',type=int,default=40)
    ap.add_argument('--width',type=int,default=20)
    args=ap.parse_args()
    decision.HERE=HERE
    file=HERE/'endpoints.json'
    rows=read(file) if file.exists() else []
    if any('extended_file' in r for r in rows):
        return
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        checker=rebuild.masks.compilers(work)
        for (extra,ends),ids in sorted(classes().items()):
            finished={i for r in rows if r['status']=='excluded' and
                      r['extensions']==list(extra) and r['native_endpoints']==list(ends)
                      for i in r['ids']}
            ids=sorted(set(ids)-finished)
            decision.encode=partial(pinned,ends=ends)
            for j in range(0,len(ids),args.width):
                if datetime.now(timezone.utc).strftime('%H:%M:%S')>=args.until:
                    return
                batch=ids[j:j+args.width]
                print(extra,ends,batch,flush=True)
                row=decision.solve(batch,list(extra),192-len(ends),args.seconds,334,work,checker)
                if row['status']=='witness':
                    extend(row,ends)
                rows.append(row)
                save(file,rows)
                print(row['status'],row.get('compressed_bytes'),flush=True)
                if row['status']=='witness':
                    return


if __name__=='__main__':
    main()
