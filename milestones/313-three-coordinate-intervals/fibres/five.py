"""Consecutive full fibres when the only deficient layer of a hexagon is omitted."""
from collections import Counter,defaultdict
from itertools import combinations
from stacks import HERE,Cube,tables
import json

def main():
    masks,links,roots=tables();cube=Cube(6);degrees=[]
    for m in masks:
        one=two=0
        for axis in range(6):
            xs=cube.neighbour(m,axis)&m;two|=one&xs;one|=xs
        degrees.append((m^one,one^two,two))
    choices=[]
    for k,m in enumerate(masks):
        table=defaultdict(list)
        for t in links[k]:table[m&masks[t]].append(t)
        choices.append(table)
    count=Counter();survivors=[];labels=[1,3,2,6,4];nine=Cube(9)
    def finish(seq):
        count["three_middle_layers_all_degree_two"]+=1
        s=sum(masks[k]<<(64*l) for k,l in zip(seq,labels))
        if not nine.forest(s):return
        count["joint_linear_forests"]+=1
        zero=[];single=[];forbidden=0
        for pos,adj in ((0,1),(4,3)):
            k=seq[pos];z,o,t=degrees[k];x=masks[seq[adj]]
            zero.append(z&~x);single.append((o&~x)|(z&x));forbidden|=t|(o&x)
        forcedends=sum(v.bit_count() for v in zero)
        if forcedends>2 or forbidden&(zero[0]|zero[1]):return
        count["possible_single_fibre_neighbour"]+=1
        required=zero[0]|zero[1]|single[0]|single[1]
        # A required site may be absent only if its affected degree-one sites
        # consume at most the remaining global endpoints.
        need=forcedends+sum((v&forbidden).bit_count() for v in single)
        if need>2:return
        count["passes_endpoint_budget"]+=1
        survivors.append(dict(seq=seq,required=required,forbidden=forbidden,forcedends=forcedends))
    def visit(seq):
        if len(seq)==5:finish(seq);return
        left,mid=seq[-2:];z,o,t=degrees[mid];L=masks[left]
        if z&~L or t&L:return
        for end in choices[mid].get(z|(o&~L),[]):visit(seq+[end])
    for r in roots:
        for n in links[r]:visit([r,n])
    report=dict(counts=count,remaining=len(survivors))
    (HERE/"five-full.json").write_text(json.dumps(report,separators=(",",":"))+"\n")
    print(report,flush=True)
    if survivors:
        (HERE/"five-survivors.json").write_text(json.dumps(survivors,separators=(",",":"))+"\n")
if __name__=="__main__":main()
