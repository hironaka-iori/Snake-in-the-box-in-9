"""Rejoin a changed short tip to a retained far connector of an aligned 191-edge snake."""
from collections import Counter
from itertools import groupby
import gzip
import json
from ports import HERE,M,N,inputs

Q=[sum(1<<(v^(1<<i)) for i in range(9)) for v in range(512)]
FAR=(1<<256)-1
ADJ=[Q[v]&FAR for v in range(256)]
TRIM=12


def bitset(values):
    return sum(1<<v for v in values)


def rows(mask):
    while mask:
        first=mask&-mask
        mask-=first
        yield first.bit_length()-1


def clean(seq):
    chosen=bitset(set(seq))
    return chosen.bit_count()==len(seq) and all((Q[v]&chosen).bit_count()==2-(i==0)-(i==len(seq)-1)
                        for i,v in enumerate(seq)) and all((u^v).bit_count()==1 for u,v in zip(seq,seq[1:]))


def join(prefix,suffix):
    p=prefix[-1]
    q=suffix[0]
    if p==q:
        path=prefix+suffix[1:]
        if clean(path):
            yield path
        return
    occupied=bitset(set(prefix+suffix))
    if occupied.bit_count()!=len(prefix)+len(suffix):
        return
    chord=(p^q).bit_count()==1
    for part in (prefix,suffix):
        for k,v in enumerate(part):
            if (Q[v]&occupied).bit_count()!=2-(k==0)-(k==len(part)-1)+int(chord and v in (p,q)):
                return
    if chord:
        yield prefix+suffix
        return
    # The only allowed neighbours on the retained paths are the two join vertices.
    forbidden=occupied^((1<<p)|(1<<q))
    room=bitset(v for v in range(256) if not ((1<<(256+v))&occupied or Q[256+v]&forbidden))
    p-=256
    q-=256
    def walk(v,available,route):
        if ADJ[v]&(1<<q):
            yield prefix+[256+w for w in route]+suffix
            return
        nexts=ADJ[v]&available
        rest=available&~ADJ[v]
        for w in rows(nexts):
            yield from walk(w,rest,route+[w])
    yield from walk(p,room,[])


def main():
    a,b,shorts,longs,maximum=inputs()
    bank=M/'334-rebuilding-all-long-returns/near/bank-191.json.gz'
    source=json.loads(gzip.decompress(bank.read_bytes()))['exact_two_returns']
    sources=source['12-35']+source['13-35']
    seen=set()
    best={}
    histogram=Counter()
    templates=0
    for seed in sources:
        old=seed['vertices']
        sol=set(seed['short'])
        oldlong=longs[seed['long_index_if_35']]
        oldtips={oldlong[0],oldlong[-1]}
        for j,large in enumerate(longs):
            if {large[0],large[-1]}!=oldtips:
                continue
            parts=[list(g) for _,g in groupby(old,lambda x:x>>8)]
            index,=(i for i,r in enumerate(parts) if set(r)==set(oldlong))
            parts[index]=large if parts[index][0]==large[0] else large[::-1]
            base=sum(parts,[])
            for direction in (1,-1):
                parts=[list(g) for _,g in groupby(base[::direction],lambda x:x>>8)]
                i,=(k for k,r in enumerate(parts) if set(r)==sol)
                shared=parts[i][0]
                for k,new in enumerate(shorts):
                    if shared not in (new[0],new[-1]):
                        continue
                    replacement=new if new[0]==shared else new[::-1]
                    pre=sum(parts[:i],[])+replacement+[256+replacement[-1]]
                    if not clean(pre):
                        continue
                    following=sum(parts[i+1:],[])
                    for depth in range(min(TRIM+1,len(parts[i+1]))):
                        suffix=following[depth:]
                        if not clean(suffix):
                            continue
                        token=(tuple(pre),tuple(suffix))
                        if token in seen:
                            continue
                        seen.add(token)
                        templates+=1
                        for p in join(pre,suffix):
                            length=len(p)-1
                            if length<187:
                                continue
                            histogram[length]+=1
                            case=(j,k)
                            if case in best and best[case]['edges']>=length:
                                continue
                            assert len(p)==len(set(p)) and all(((v^w).bit_count()==1)==(ix+1==iy)
                                for ix,v in enumerate(p) for iy in range(ix+1,len(p)) for w in (p[iy],))
                            near={v for v in p if v<256}
                            assert near==set(a+b+new+large)
                            marked=[set(g) for _,g in groupby(p,lambda v:v>>8)][1:-1]
                            assert set(large) in marked and set(new) in marked
                            best[case]=dict(edges=length,long=j,short=k,archive_191=seed['archive_index'],
                                            depth=depth,direction=direction,vertices=p)
    result=dict(trim_limit=TRIM,templates=templates,lengths_with_multiplicities=dict(histogram),
                best_for_each_reached_placement=list(best.values()))
    (HERE/'local.json.gz').write_bytes(gzip.compress((json.dumps(result,separators=(',',':'))+'\n').encode(),mtime=0))
    print('templates',templates,'lengths',histogram,'best',Counter(r['edges'] for r in best.values()))
    print('outside examples',[(k,r['edges']) for k,r in best.items() if k[0] in (378,408,563,565)])


if __name__=='__main__':
    main()
