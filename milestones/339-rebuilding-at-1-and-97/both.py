"""Join the two new crossings, optionally extending the second marked arm."""
from transfer import HERE,read,PREVIOUS,catalogue,M,ADJ
from hashlib import sha256
import json,sys

sys.path.insert(0,str(M/'334-rebuilding-all-long-returns/near'))
from repair import solve


def main():
    P=read(PREVIOUS/'paths-34.json.gz')
    ids=[i for i,p in enumerate(P) if (p[0],p[-1])==(1,97)]
    assert len(ids)==20
    records=[]
    sources={}
    length=int(sys.argv[2])
    for f in sorted(HERE.glob(f'*-{length}-*.json')):
        if not f.name.startswith(('witness-','transfer-')):
            continue
        p=read(f)['vertices']
        F=frozenset(x for x in p if x>=256)
        sources.setdefault(F,f.name)
    assert sources
    budget=int(sys.argv[1])
    for F,name in sources.items():
        for row in catalogue(ids,[42]):
            i=row['id']
            a=row['native']
            assert a&set(ADJ[193])=={201} and 193 not in a
            for extend in (False,True):
                near=a|({193} if extend else set())
                ports={257,353,417,434}
                paths,stats=solve(near,ports,set(F),budget,1)
                record=dict(source=name,index=i,extension=extend,**stats,count=len(paths))
                if paths:
                    p=max(paths,key=len)
                    key=sha256(','.join(map(str,p)).encode()).hexdigest()[:12]
                    file=f'both-{len(p)-1}-{i}-{key}.json'
                    record.update(maximum=len(p)-1,file=file)
                    (HERE/file).write_bytes((json.dumps(dict(vertices=p,edges=len(p)-1,
                        index34=i,extra_193=extend,source=name,removed=sorted(F-set(p)),
                        inserted=sorted(set(p)-near-F)),separators=(',',':'))+'\n').encode())
                    print(name,i,extend,len(p)-1,flush=True)
                records.append(record)
    (HERE/f'both-{length}-{budget}.json').write_bytes((json.dumps(records,indent=1)+'\n').encode())
    print(len(records),sum(r['trials'] for r in records),sum(r['count'] for r in records))


if __name__=='__main__':
    main()
