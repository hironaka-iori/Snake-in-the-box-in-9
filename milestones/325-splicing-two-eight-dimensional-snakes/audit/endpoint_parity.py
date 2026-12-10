"""Exact longest splices at sparse placements using endpoint marks and crossings."""
from collections import Counter
import gzip
from itertools import combinations
import json
from pathlib import Path
from time import perf_counter
from prefix_audit import HERE, induced, read, relative_permutation


class Parent:
    def __init__(self,p,common):
        size=len(p)
        self.sites=p
        self.cross_index=[p.index(v) for v in common]
        endings={0,size-1}|{i+t for i in self.cross_index for t in range(-2,3) if 0<=i+t<size}
        self.candidates=sorted(endings)
        # Bit j is the horizontal edge following position j, for 0<=j<size-1.
        self.suffix=[(1<<(size-1))-(1<<j) for j in range(size)]
        self.end_pairs={0:[(0,())],
                        1:[(self.suffix[i],(i,)) for i in self.candidates],
                        2:[(self.suffix[i]^self.suffix[j],(i,j))
                           for i,j in combinations(self.candidates,2)]}

    def minimum_port_deletions(self,ports):
        selected={i for j,i in enumerate(self.cross_index) if ports>>j&1}
        # On the ordered list of sites outside selected, the one or two
        # neighbouring options of an interior port form an interval.
        hit=set()
        for i in sorted(selected):
            if i in (0,len(self.sites)-1):
                continue
            choices={i-1,i+1}-selected
            if not choices:
                return len(self.sites)
            if not hit&choices:
                hit.add(max(choices))
        return len(hit)

    def states(self,ports,endpoint_count):
        cross_bits=0
        cross_boundary=0
        for j,i in enumerate(self.cross_index):
            if ports>>j&1:
                cross_bits|=1<<i
                cross_boundary^=self.suffix[i]
        for boundary,ends in self.end_pairs[endpoint_count]:
            horizontal=cross_boundary^boundary
            # No horizontal degree two is possible at a crossing site.
            if horizontal&(horizontal<<1)&cross_bits:
                continue
            selected=horizontal|(horizontal<<1)|cross_bits
            if horizontal!=selected&(selected>>1):
                continue
            if any(not selected>>i&1 for i in ends):
                continue
            available=sum(1<<j for j,i in enumerate(self.cross_index) if selected>>i&1)
            yield selected.bit_count(),available,selected,ends


def recover(parents,layer_states,common,cube=256):
    graph={}
    for layer,(parent,state) in enumerate(zip(parents,layer_states)):
        mask=state[2]
        for i,v in enumerate(parent.sites):
            if not mask>>i&1:
                continue
            node=v+cube*layer
            graph[node]=[]
            for j in (i-1,i+1):
                if 0<=j<len(parent.sites) and mask>>j&1:
                    graph[node].append(parent.sites[j]+cube*layer)
    for v in common:
        if v in graph and v+cube in graph:
            graph[v].append(v+cube)
            graph[v+cube].append(v)
    tips=[v for v in graph if len(graph[v])==1]
    assert len(tips)==2 and all(1<=len(s)<=2 for s in graph.values())
    path=[tips[0]]
    while True:
        neighbours=graph[path[-1]]
        nxt=[v for v in neighbours if len(path)==1 or v!=path[-2]]
        if not nxt:
            break
        path.append(nxt[0])
    assert path[-1]==tips[1]
    return path


def longest(a,b,dimension=8):
    common=sorted(set(a)&set(b))
    parents=Parent(a,common),Parent(b,common)
    cube=1<<dimension
    best=max((a,[v+cube for v in b]),key=len)
    tally=Counter()
    for ports in range(1,1<<len(common)):
        splits=[(1,1)] if ports.bit_count()%2 else [(0,2),(2,0)]
        for da,db in splits:
            candidates_a=sorted(parents[0].states(ports,da),reverse=True)
            candidates_b=sorted(parents[1].states(ports,db),reverse=True)
            for sa in candidates_a:
                for sb in candidates_b:
                    if sa[0]+sb[0]<=len(best):
                        break
                    if sa[1]&sb[1]!=ports:
                        continue
                    tally['checked_component_orders']+=1
                    path=recover(parents,(sa,sb),common,cube)
                    if len(path)>len(best):
                        best=path
    induced(best,dimension+1)
    return dict(edges=len(best)-1,vertices=best,common=common,
        endpoint_candidate_counts=[len(p.candidates) for p in parents],
        crossing_sets=(1<<len(common))-1,**tally)


def main():
    d=read(HERE.parent/'rare-results.json')
    a=d['labels']['donor-20']
    row=d['cases']['donor-20|donor-20|100']
    assert row['rank_end']==40320
    lines=gzip.decompress((HERE.parent/row['alignment_counts']).read_bytes()).decode('ascii').splitlines()
    results=[]
    for line in lines:
        kind,rank,t,overlap,length,_=line.split()
        assert kind=='L'
        perm=relative_permutation(int(rank),8)
        b=[int(t)^sum(1<<perm[k] for k in range(8) if v>>k&1) for v in a]
        start=perf_counter()
        witness=longest(a,b)
        assert len(witness['common'])==int(overlap) and witness['edges']==int(length)
        witness.update(permutation_rank=int(rank),translation=int(t),permutation=perm)
        results.append(witness)
        print(rank,t,length,round(perf_counter()-start,3),flush=True)
    (HERE/'sparse-parity-maxima.json').write_text(json.dumps(results,separators=(',',':'))+'\n',
                                                 encoding='utf8',newline='\n')


if __name__=='__main__':
    main()
