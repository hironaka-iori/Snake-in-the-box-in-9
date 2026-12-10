"""Bound the number of sites a 192-edge snake needs outside two placed Carlson paths."""
import argparse
from collections import Counter
from functools import lru_cache
import gzip
from itertools import permutations
from pathlib import Path
from time import monotonic
from search import HERE, read, save

def elements(bits):
    while bits:
        v = bits & -bits
        yield v.bit_length()-1
        bits ^= v

def forest_in_host(p,q,extra):
    total = len(p)+len(q)
    quota = 193-extra
    budget = total-quota
    vertices = p+[256+w for w in q]
    ids = {v:i for i,v in enumerate(vertices)}
    neighbours = [sum(1<<ids[u] for b in range(9) if (u:=v^(1<<b)) in ids) for v in vertices]
    bad = [(1<<i)|nb for i,nb in enumerate(neighbours) if nb.bit_count()>=3]
    assert all(mask.bit_count()==4 for mask in bad)
    all_sites = (1<<total)-1
    calls = 0

    def terminal(available):
        parts=[]
        while available:
            first = available & -available
            part=first
            active=first
            while active:
                u=active & -active
                active ^= u
                nxt = neighbours[u.bit_length()-1] & available & ~part
                part |= nxt
                active |= nxt
            available ^= part
            if all((neighbours[i]&part).bit_count()==2 for i in elements(part)):
                part ^= first
            parts.append(part)
        chosen=sorted(parts,key=int.bit_count,reverse=True)[:extra+1]
        if sum(c.bit_count() for c in chosen)<quota:
            return None
        return [[vertices[i] for i in elements(c)] for c in chosen]

    @lru_cache(maxsize=2048)
    def visit(deleted):
        nonlocal calls
        calls+=1
        left=budget-deleted.bit_count()
        uncovered=[c for c in bad if not (c & deleted)]
        if not uncovered:
            return terminal(all_sites ^ deleted)
        if not left:
            return None
        used=0
        lower=0
        for c in uncovered:
            if not (used&c):
                used|=c
                lower+=1
        if lower>left:
            return None
        hits=Counter(i for c in uncovered for i in elements(c))
        # Low total overlap between this constraint and others makes the
        # subsequent disjoint-constraint lower bound effective.
        branch=min(uncovered,key=lambda c:sum(hits[i] for i in elements(c)))
        for i in sorted(elements(branch),key=hits.get,reverse=True):
            solution=visit(deleted | (1<<i))
            if solution:
                return solution
        return None

    answer=visit(0)
    return answer,calls

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--outside',type=int,nargs='+',default=[1,2,3,4])
    ap.add_argument('--seconds',type=float,default=60)
    args=ap.parse_args()
    start=monotonic()
    primary=read(HERE/'self-results.json')
    case=primary['cases']['donor-20|donor-20|188']
    assert case['rank_end']==40320 and case['candidate_frames']==2651
    p=primary['labels']['donor-20']
    frames=[list(map(int,l.split()[1:4])) for l in
            gzip.decompress((HERE/case['alignment_counts']).read_bytes()).decode('ascii').splitlines()]
    assert len(frames)==len({(r,t) for r,t,i in frames})==2651
    dimensions=list(permutations(range(8)))
    output=HERE/'outside.json'
    ledger=read(output) if output.exists() else {}
    for k in args.outside:
        assert 0<=k<=4
        candidates=[x for x in frames if x[2]<=2*(5+k)+1]
        count=sum(int(v) for i,v in case['histogram'].items() if int(i)<=2*(5+k)+1)
        assert len(candidates)==count
        result=ledger.setdefault(str(k),dict(outside=k,candidate_frames=count,examined=0,states=0,
                                             possible_frames=[],example=None))
        for rank,t,overlap in candidates[result['examined']:]:
            if monotonic()-start>args.seconds:
                save(output,ledger)
                return
            perm=dimensions[rank]
            q=[t ^ sum(1<<perm[j] for j in range(8) if v&(1<<j)) for v in p]
            assert len(set(p)&set(q))==overlap
            ans,states=forest_in_host(p,q,k)
            result['examined']+=1
            result['states']+=states
            if ans:
                result['possible_frames'].append([rank,t])
                if result['example'] is None:
                    result['example']=dict(rank=rank,shift=t,occupied_components=ans)
            if result['examined']%64==0:
                save(output,ledger)
        result['complete']=True
        save(output,ledger)
        print(k,count,'relaxed placements',len(result['possible_frames']),flush=True)

if __name__=='__main__':
    main()
