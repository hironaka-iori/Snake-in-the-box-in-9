"""Exhaust all compatible far subsets when two parent connectors are retained."""
from itertools import combinations,groupby
from pathlib import Path
import json
from witnesses import checked

HERE=Path(__file__).resolve().parent


def calculate(p,n,axis,side):
    groups=[list(g) for _,g in groupby(p,lambda v:v>>axis&1)]
    native={v for v in p if v>>axis&1==side}
    far={v for v in range(1<<n) if v>>axis&1!=side}
    connectors=[j for j,g in enumerate(groups) if j not in (0,len(groups)-1) and g[0] in far]
    bit=lambda v:1<<v
    mask=lambda s:sum(map(bit,s))
    neighbours={v:mask(v^1<<b for b in range(n)) for v in range(1<<n)}
    cases=[]
    for release in connectors:
        fixed=native|{v for j in connectors if j!=release for v in groups[j]}
        core=mask(fixed)
        rim=mask(v for v in fixed if (core&neighbours[v]).bit_count()==1)
        saturated=core^rim
        assert all((core&neighbours[v]).bit_count() in (1,2) for v in fixed)
        available=sorted(v for v in far-fixed if not neighbours[v]&saturated and
                         (neighbours[v]&core).bit_count()<=2)
        all_subsets=1<<len(available)
        tally={}
        maximum=-1;models=[]
        for k in range(len(available),-1,-1):
            if len(fixed)+k<len(p): break
            count=0
            for extra in combinations(available,k):
                selected=core|mask(extra)
                ends=[]
                for v in fixed|set(extra):
                    degree=(neighbours[v]&selected).bit_count()
                    if degree==1:ends.append(v)
                    if degree not in (1,2) or len(ends)>2:break
                else:
                    if len(ends)!=2:continue
                    walk=[min(ends)];last=0
                    while walk[-1]!=max(ends):
                        next_bit=selected&neighbours[walk[-1]]&~last
                        assert next_bit.bit_count()==1
                        last=bit(walk[-1])
                        walk.append(next_bit.bit_length()-1)
                    if len(walk)!=selected.bit_count(): continue
                    checked(walk,n)
                    count+=1
                    if maximum<0: maximum=len(walk)-1
                    if len(walk)-1==maximum:models.append(walk)
            tally[len(fixed)+k-1]=count
        assert maximum>=len(p)-1
        cases.append(dict(released_block=release,retained_blocks=[j for j in connectors if j!=release],
                     fixed_vertices=len(fixed),eligible_far_sites=available,total_subsets=all_subsets,
                     exact_counts_at_or_above_parent=tally,maximum=maximum,extremal_paths=models))
    return cases


if __name__=='__main__':
    for n in (6,7,8):
        d=json.loads((HERE/f'q{n}-candidate.json').read_bytes())['example']
        rows=calculate(d['placed_parent'],n,d['target_axis'],d['target_side'])
        out=dict(dimension=n,parent=d['placed_parent'],optimum=d['target_path'],axis=d['target_axis'],
                 side=d['target_side'],parent_pairs=checked(d['placed_parent'],n),
                 optimum_pairs=checked(d['target_path'],n),one_released=rows)
        (HERE/f'q{n}-ceiling.json').write_text(json.dumps(out,indent=1)+'\n')
        print(n,[(r['released_block'],r['maximum'],len(r['extremal_paths']),len(r['eligible_far_sites'])) for r in rows])
