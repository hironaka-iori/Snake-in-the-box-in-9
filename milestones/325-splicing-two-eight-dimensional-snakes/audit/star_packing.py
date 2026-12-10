"""Find short deletion lower bounds from disjoint closed neighbourhoods of degree-three sites."""
from collections import Counter
import gzip
import json
from prefix_audit import HERE, read, relative_permutation


def star_sets(a,b):
    where={v:i for i,v in enumerate(a)}
    stars=[]
    for j,v in enumerate(b):
        if v not in where:
            continue
        i=where[v]
        centre=(1<<i)|(1<<(len(a)+j))
        if 0<i<len(a)-1:
            stars.append((i,centre|(1<<(i-1))|(1<<(i+1))))
        if 0<j<len(b)-1:
            t=len(a)+j
            stars.append((t,centre|(1<<(t-1))|(1<<(t+1))))
    return stars


def packing(stars,need):
    n=len(stars)
    conflicts=[sum(1<<j for j,(_,mask) in enumerate(stars) if mask&other) for _,other in stars]
    def seek(active,selected):
        if len(selected)==need:
            return selected
        if active.bit_count()<need-len(selected):
            return None
        # Disjoint pairs are impossible within every clique of conflicting stars.
        work=active
        groups=0
        best=None
        best_degree=n+1
        while work:
            fit=work
            while fit:
                bit=fit&-fit
                v=bit.bit_length()-1
                deg=(conflicts[v]&active).bit_count()
                if deg<best_degree:
                    best_degree,best=deg,v
                work&=~bit
                fit&=conflicts[v]&work
            groups+=1
        if groups<need-len(selected):
            return None
        return seek(active&~conflicts[best],selected+[best]) or seek(active&~(1<<best),selected)
    ids=seek((1<<n)-1,[])
    if not ids:
        return []
    used=0
    for i in ids:
        assert not used&stars[i][1]
        used|=stars[i][1]
    return [stars[i][0] for i in ids]


def run():
    ledger=read(HERE.parent/'self-results.json')
    a=ledger['labels']['donor-20']
    cases={}
    for threshold in (192,188):
        target=ledger['cases'][f'donor-20|donor-20|{threshold}']
        lines=gzip.decompress((HERE.parent/target['alignment_counts']).read_bytes()).decode('ascii').splitlines()
        certs=[]
        for line in lines:
            _,rank,t,overlap,result,_=line.split()
            p=relative_permutation(int(rank),8)
            b=[int(t)^sum(1<<p[k] for k in range(8) if v>>k&1) for v in a]
            assert len(set(a)&set(b))==int(overlap) and not int(result)
            required=len(a)+len(b)-threshold
            proof=packing(star_sets(a,b),required)
            certs.append([int(rank),int(t),int(overlap),proof])
        cases[str(threshold)]=certs
        print(threshold,'covered',sum(bool(r[-1]) for r in certs),'of',len(certs),
              'uncovered overlap',Counter(r[2] for r in certs if not r[-1]))
    text=json.dumps(cases,separators=(',',':'))+'\n'
    (HERE/'star-certificates.json.gz').write_bytes(gzip.compress(text.encode(),mtime=0))


if __name__=='__main__':
    run()
