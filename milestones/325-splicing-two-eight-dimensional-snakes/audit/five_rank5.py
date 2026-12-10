"""Enumerate every exact rank-5 forest by its six largest component capacities."""
from collections import Counter
import gzip
from itertools import combinations,product
import json
from outside_cover import HERE,bits

ADJ=[sum(1<<(v^(1<<b)) for b in range(9)) for v in range(512)]


def components(sites):
    result=[]
    rest=sites
    while rest:
        chip=rest&-rest
        group=chip
        frontier=chip
        rest^=chip
        while frontier:
            nxt=0
            for v in bits(frontier):
                nxt|=ADJ[v]
            frontier=nxt&rest
            group|=frontier
            rest^=frontier
        result.append(group)
    return result


def exact_forests(carrier):
    pieces=components(carrier)
    cycles=[all((ADJ[v]&p).bit_count()==2 for v in bits(p)) for p in pieces]
    values=[p.bit_count()-int(is_cycle) for p,is_cycle in zip(pieces,cycles)]
    assert sum(sorted(values,reverse=True)[:6])==188
    for chosen in combinations(range(len(pieces)),min(6,len(pieces))):
        if sum(values[i] for i in chosen)!=188:
            continue
        core=sum(pieces[i] for i in chosen)
        options=[list(bits(pieces[i])) for i in chosen if cycles[i]]
        for omissions in product(*options):
            yield core^sum(1<<v for v in omissions)


def main():
    rows=json.loads(gzip.decompress((HERE/'five-carriers.json.gz').read_bytes()))
    r=rows['5,164']
    sites=r['all_parent_vertices']
    host=sum(1<<v for v in sites)
    outside=set(range(512))-set(sites)
    forests=set()
    for text in r['deleted_position_masks']:
        omitted=sum(1<<sites[i] for i in bits(int(text,16)))
        forests.update(exact_forests(host^omitted))
    hist=Counter()
    surviving=[]
    for f in forests:
        assert f.bit_count()==188
        internal=sum(1<<v for v in bits(f) if (ADJ[v]&f).bit_count()==2)
        eligible=sum(1<<v for v in outside if not ADJ[v]&internal and (ADJ[v]&f).bit_count()<=2)
        groups=sum(bool(c&f) for c in components(f|eligible))
        hist[groups]+=1
        if groups==1:
            surviving.append(hex(f))
    data=dict(rank=5,translation=164,carriers=len(r['deleted_position_masks']),exact_forests=len(forests),
              eligible_connected_groups=dict(sorted(hist.items())),connected_exact_forests=sorted(surviving))
    (HERE/'five-rank5-forest-audit.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8',newline='\n')
    print({k:v for k,v in data.items() if k!='connected_exact_forests'})


if __name__=='__main__':
    main()
