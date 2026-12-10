"""Check candidate crossing subsets against forced omissions in each ordered donor."""
import gzip
from collections import Counter
from itertools import combinations
import json
from endpoint_parity import HERE, Parent, read, recover, relative_permutation


def evaluate(a,b,threshold,overlap_omissions=False):
    common=sorted(set(a)&set(b))
    parents=Parent(a,common),Parent(b,common)
    deletion_budget=len(a)+len(b)-threshold-1
    smallest=len(common)+1
    counts=Counter()
    examples=[]
    for c in range(max(1,len(common)-deletion_budget),min(len(common),deletion_budget+1)+1):
        for chosen in combinations(range(len(common)),c):
            ports=sum(1<<j for j in chosen)
            horizontal=sum(p.minimum_port_deletions(ports) for p in parents)
            if overlap_omissions:
                chosen_sites={common[j] for j in chosen}
                horizontal+=sum(all((v^w).bit_count()>1 for w in chosen_sites)
                    for v in common if v not in chosen_sites)
            counts['crossing_subsets']+=1
            smallest=min(smallest,horizontal)
            if horizontal<=deletion_budget:
                counts['surviving_subsets']+=1
                examples.append([common[j] for j in chosen])
                splits=[(1,1)] if c%2 else [(0,2),(2,0)]
                for ends0,ends1 in splits:
                    states0=[state for state in parents[0].states(ports,ends0)
                             if len(a)-state[0]<=deletion_budget]
                    states1=[state for state in parents[1].states(ports,ends1)
                             if len(b)-state[0]<=deletion_budget]
                    for x in states0:
                        for y in states1:
                            if x[0]+y[0]<=threshold or x[1]&y[1]!=ports:
                                continue
                            counts['degree_feasible_pairs']+=1
                            snake=recover(parents,(x,y),common)
                            assert len(snake)<=threshold
    return dict(counts,minimum_required_horizontal_deletions=smallest,surviving_port_sets=examples)


def main():
    source=read(HERE.parent/'self-results.json')
    a=source['labels']['donor-20']
    row=source['cases']['donor-20|donor-20|192']
    assert row['rank_end']==40320
    frames=gzip.decompress((HERE.parent/row['alignment_counts']).read_bytes()).decode('ascii').splitlines()
    decisions=[]
    for line in frames:
        tag,rank,t,overlap,found,_=line.split()
        assert tag=='F' and int(found)==0
        p=relative_permutation(int(rank),8)
        b=[int(t)^sum(1<<p[k] for k in range(8) if v>>k&1) for v in a]
        assert len(set(a)&set(b))==int(overlap)
        r=evaluate(a,b,192)
        r.update(permutation_rank=int(rank),translation=int(t),overlap=int(overlap))
        decisions.append(r)
    dest=HERE/'threshold192-horizontal.json'
    dest.write_text(json.dumps(decisions,separators=(',',':'))+'\n',encoding='utf8',newline='\n')
    print('frames',len(decisions),'survive',sum(bool(r['surviving_port_sets']) for r in decisions),
          'subsets',sum(r['crossing_subsets'] for r in decisions),'survive',sum(len(r['surviving_port_sets']) for r in decisions))


if __name__=='__main__':
    main()
