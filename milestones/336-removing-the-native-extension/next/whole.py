"""Exclude the 192 threshold near the four distinct opposite parents with all 3,580 returns."""
from collections import Counter
from starts import HERE,SOURCE,read,save,solve
from repair import mask,vertices,N


def can_reduce(occupation,offenders,droppable,budget):
    for v in offenders:
        if occupation>>v&1 and (N[v]&occupation).bit_count()>2:
            if not budget:return False
            choices=(1<<v|N[v])&occupation&droppable
            return any(can_reduce(occupation^(1<<w),offenders,droppable,budget-1)
                       for w in vertices(choices))
    return True


def main():
    orders=read(HERE/'paths-34.json.gz');ext=read(HERE/'extensions.json.gz')
    sources={r['far_hex']:r for r in read(HERE/'eight-seeds.json')}
    results=[]
    for hex_far,row in sources.items():
        parent=read(SOURCE/row['source_file'])
        fixed={v for v in parent['vertices'] if v<256}-set(parent['long'])
        far={v for v in parent['vertices'] if v>=256}
        f=mask(far)
        fixed_mask=mask(fixed)
        count=Counter();remaining=[]
        for i,p in enumerate(orders):
            interior=mask(v+256 for v in p[1:-1])
            square=mask(x['forbidden_mirror'] for x in ext[i]['extensions'])
            force=f&(interior|square)
            if force.bit_count()>2:
                count['forced_omissions']+=1;continue
            near=fixed|set(p)
            ports={256+u for u in (p[0],p[-1],*parent['short_tips'])}
            port_mask=mask(ports)
            assert not force&port_mask
            initial=f&~force|fixed_mask|mask(p)|port_mask
            # Check the new required ports and every one of their occupied far neighbours.
            potential=port_mask
            for v in vertices(port_mask&~f):potential|=N[v]&initial
            offenders=[v for v in vertices(potential) if (N[v]&initial).bit_count()>2]
            if not can_reduce(initial,offenders,f&~port_mask,2-force.bit_count()):
                count['degree']+=1;continue
            found,metrics=solve(near,ports,far,2,192)
            assert not found
            remaining.append(dict(index34=i,forced=sorted(vertices(force)),**metrics))
        count['subset_search']=len(remaining)
        assert sum(count.values())==len(orders)
        results.append(dict(seed=row['archive'],far_hex=hex_far,classification=dict(count),retained=remaining))
    save(HERE/'whole-family-two-omissions.json.gz',results)
    print([(r['seed'],r['classification']) for r in results])
    print('remainder',sum(x['trials'] for r in results for x in r['retained']),
          sum(x['candidate_subsets'] for r in results for x in r['retained']))


if __name__=='__main__':main()
