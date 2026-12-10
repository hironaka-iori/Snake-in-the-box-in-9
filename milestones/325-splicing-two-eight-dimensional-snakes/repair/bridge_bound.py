"""Screen independent carriers when their six components must each survive as one interval."""
from collections import Counter
from itertools import combinations
import gzip
import json
from repair import HERE,NEAR,ordered,save


def possible(parts,host,remaining):
    sites=set().union(*map(set,parts))
    endpoints=[]
    for i,p in enumerate(parts):
        for seq in (p,p[::-1]):
            for k in range(remaining+1):
                endpoints.append((i,seq[k],set(seq[:k])))
    links=[set() for _ in parts]
    for (i,x,dx),(j,y,dy) in combinations(endpoints,2):
        if i==j or len(dx)+len(dy)>remaining or (x^y).bit_count()!=2:continue
        for w in (NEAR[x]&NEAR[y])-host:
            # The outside site already uses both path edges at x and y.
            # All other original neighbours must be in the omitted intervals.
            required=dx|dy|((NEAR[w]&sites)-{x,y})
            if len(required)<=remaining:
                links[i].add(j);links[j].add(i);break
    reached={0};queue=[0]
    for i in queue:
        fresh=links[i]-reached;reached|=fresh;queue.extend(fresh)
    return len(reached)==len(parts)


def main():
    raw=json.loads(gzip.decompress((HERE.parent/'audit/five-carriers.json.gz').read_bytes()))
    data={}
    for key in ('0,32','512,169','16328,130'):
        row=raw[key];vertices=row['all_parent_vertices'];host=set(vertices);counts=Counter()
        for keymask in row['deleted_position_masks']:
            bits=int(keymask,16)
            sites={v for i,v in enumerate(vertices) if not bits>>i&1}
            allowance=len(sites)-188
            try: parts=ordered(sites)
            except ValueError:counts['other shapes']+=1;continue
            if len(parts)!=6 or min(map(len,parts))<=allowance:
                counts['other shapes']+=1;continue
            status='still possible' if possible(parts,host,allowance) else 'disconnected'
            counts[status]+=1
        data[key]=dict(carriers=row['carrier_count'],outcomes=counts)
    save(HERE/'bridge-bound.json',data);print(data)


if __name__=='__main__':main()
