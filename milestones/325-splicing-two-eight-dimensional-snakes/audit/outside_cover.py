"""Check the four-outside-site obstruction through binary omission constraints."""
from collections import Counter
from bisect import bisect_right
import gzip
from itertools import combinations
import json
from endpoint_parity import HERE, Parent, read, relative_permutation


def bits(mask):
    while mask:
        bit=mask&-mask
        yield bit.bit_length()-1
        mask^=bit


def capacities(parents,removed,limit):
    n=len(parents[0].sites)
    full=(1<<n)-1
    left=full&~removed
    right=full&~(removed>>n)
    starts=[]
    sizes=[]
    for sites in (left,right):
        first=list(bits(sites&~(sites<<1)))
        final=bits(sites&~(sites>>1))
        starts.append(first)
        sizes.extend(j-i+1 for i,j in zip(first,final))
    root=list(range(len(sizes)))
    def find(i):
        while root[i]!=i:
            i=root[i]
        return i
    for i,j in zip(parents[0].cross_index,parents[1].cross_index):
        if left>>i&1 and right>>j&1:
            u=find(bisect_right(starts[0],i)-1)
            v=find(len(starts[0])+bisect_right(starts[1],j)-1)
            if u==v:
                sizes[u]-=1
            else:
                root[v]=u
                sizes[u]+=sizes[v]
                sizes[v]=0
    return sum(sorted(sizes,reverse=True)[:limit])


def binary_constraints(a,b,parents,ports):
    constraints=set()
    for j,(i,k) in enumerate(zip(parents[0].cross_index,parents[1].cross_index)):
        if not ports>>j&1:
            constraints.add((1<<i)|(1<<(len(a)+k)))
    for off,p in ((0,parents[0]),(len(a),parents[1])):
        crossing={i for j,i in enumerate(p.cross_index) if ports>>j&1}
        for i in crossing:
            if 0<i<len(p.sites)-1:
                constraints.add(sum(1<<(off+j) for j in {i-1,i+1}-crossing))
    return sorted(constraints,key=lambda x:(x.bit_count(),x))


def frame(a,b,k,possible=None):
    quota=193-k
    budget=len(a)+len(b)-quota
    common=sorted(set(a)&set(b))
    parents=Parent(a,common),Parent(b,common)
    stats=Counter()
    best=0
    evaluated=set()
    def cover(constraints,deleted):
        nonlocal best
        stats['cover_nodes']+=1
        if not constraints:
            if deleted in evaluated:
                return
            evaluated.add(deleted)
            capacity=capacities(parents,deleted,k+1)
            best=max(best,capacity)
            if capacity>=quota:
                if possible is None:
                    raise AssertionError('feasible relaxed forest')
                possible[deleted]=capacity
            stats['terminal_covers']+=1
            return
        remaining=budget-deleted.bit_count()
        if not remaining:
            return
        matched=0
        packed=0
        for mask in constraints:
            if not mask&matched:
                packed+=1
                if packed>remaining:
                    return
                matched|=mask
        for x in bits(constraints[0]):
            chosen=1<<x
            cover([c for c in constraints if not c&chosen],deleted|chosen)
    for c in range(max(0,len(common)-budget),min(len(common),budget+1)+1):
        for subset in combinations(range(len(common)),c):
            ports=sum(1<<j for j in subset)
            missing={common[j] for j in range(len(common)) if not ports>>j&1}
            extra=sum(all((v^common[j]).bit_count()>1 for j in subset) for v in missing)
            if extra+sum(p.minimum_port_deletions(ports) for p in parents)>budget:
                continue
            constraints=binary_constraints(a,b,parents,ports)
            if 0 in constraints:
                continue
            stats['surviving_crossing_sets']+=1
            cover(constraints,0)
    return dict(stats,best_leaf_capacity=best)


def main():
    k=4
    cases=read(HERE.parent/'self-results.json')
    a=cases['labels']['donor-20']
    stars=json.loads(gzip.decompress((HERE/'star-certificates.json.gz').read_bytes()))['188']
    rows=[]
    for rank,t,intersection,proof in stars:
        if proof:
            assert len(proof)==10
            continue
        p=relative_permutation(rank,8)
        b=[t^sum(1<<p[k] for k in range(8) if v>>k&1) for v in a]
        assert len(set(a)&set(b))==intersection
        counts=frame(a,b,k)
        counts.update(rank=rank,translation=t,overlap=intersection)
        rows.append(counts)
    summary=dict(allowance=k,eligible_placements=len(stars),star_exclusions=len(stars)-len(rows),
                 binary_exclusions=len(rows),remaining_placements=rows)
    (HERE/'four-outside-evidence.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='utf8',newline='\n')
    print('complete',len(stars),'extra cases',len(rows),'largest enumerated leaf size',
          max(r['best_leaf_capacity'] for r in rows), 'qualified crossing masks',
          sum(r.get('surviving_crossing_sets',0) for r in rows))


if __name__=='__main__':
    main()
