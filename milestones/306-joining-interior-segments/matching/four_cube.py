"""Count every four-cube snake from projected sequences and colour partitions."""
from collections import Counter
from itertools import product
from math import perm
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent

def four_colourings(base):
    length=len(base)
    private_parity=[0]
    for x,y in zip(base,base[1:]):
        private_parity.append(private_parity[-1]^(x==y))
    parent=list(range(length))
    def find(i):
        while parent[i]!=i:
            parent[i]=parent[parent[i]]
            i=parent[i]
        return i
    different=[]
    for i in range(length):
        for j in range(i):
            same_base=base[i]==base[j]
            same_parity=private_parity[i]==private_parity[j]
            if j+1==i:
                if same_base:different.append((i,j))
                else:parent[find(i)]=find(j)
            elif same_base and not same_parity:
                parent[find(i)]=find(j)
            elif same_parity:
                # In Q1 unequal base vertices always have distance one.
                different.append((i,j))
    labels={root:k for k,root in enumerate(sorted({find(i) for i in range(length)}))}
    adj=[set() for root in labels]
    for i,j in different:
        a,b=labels[find(i)],labels[find(j)]
        if a==b:return 0
        adj[a].add(b);adj[b].add(a)
    order=sorted(range(len(adj)),key=lambda u: -len(adj[u]))
    chosen=[-1]*len(adj)
    def assignments(k,used):
        if k==len(order):return perm(4,used)
        u=order[k];unavailable={chosen[v] for v in adj[u]}
        count=0
        for c in range(min(4,used+1)):
            if c not in unavailable:
                chosen[u]=c
                count+=assignments(k+1,max(c+1,used))
        chosen[u]=-1
        return count
    return assignments(0,0)

def direct_four_cube():
    counts=Counter()
    def grow(vertices):
        counts[len(vertices)-1]+=1
        v=vertices[-1]
        for axis in range(4):
            u=v^(1<<axis)
            if all((u^w).bit_count()>=2 for w in vertices[:-1]):grow(vertices+[u])
    grow([0])
    return {k:v*16 for k,v in counts.items()}

def main():
    direct=direct_four_cube();table={}
    for edges in range(9):
        hist=Counter()
        for tail in product(range(2),repeat=edges):
            hist[four_colourings((0,)+tail)]+=1
        labelled=4*sum(k*v for k,v in hist.items())
        assert labelled==direct.get(edges,0)
        table[edges]=dict(projected_start_zero=2**edges,full_ordered_lifts=labelled,
                          chromatic_values=dict(sorted(hist.items())))
    example=[0,0,0,0,0,1,1,1];chi=four_colourings(example)
    assert chi==24 and max(direct)==7
    report=dict(dimension=4,omitted=3,example=example,example_initial_parity_fixed=chi,
                example_ordered_lifts=2*chi,table=table)
    (HERE/"four-cube.json").write_text(json.dumps(report,indent=2)+"\n",encoding="ascii")
    print("Q4 ordered paths by number of edges", {k:v["full_ordered_lifts"] for k,v in table.items()})
if __name__=="__main__":main()
