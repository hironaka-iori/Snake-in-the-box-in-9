"""Replace the complete short return at the verified 191-edge native state 73."""
from argparse import ArgumentParser
from collections import Counter
from itertools import groupby
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import sys

from one_step import decide, rebuild

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE/'geometry/iterations'))
from iterate import reconstruct
from replay import stored_masks

def write(path, obj):
    path.write_text(json.dumps(obj,indent=2)+'\n',encoding='utf8',newline='\n')

def main():
    ap=ArgumentParser()
    ap.add_argument('--solve',action='store_true')
    ap.add_argument('--seconds',type=float,default=7)
    ap.add_argument('--seed',type=int,default=32973)
    args=ap.parse_args()
    data=json.loads(gzip.decompress((HERE/'geometry/iterations/records-any.json.gz').read_bytes()))
    runs=reconstruct(data,73)
    short=set(runs[4])
    fixed=set().union(*(set(r) for k,r in runs.items() if k!=4))
    adj=[{v^(1<<j) for j in range(8)} for v in range(256)]
    domain=set(range(256))-fixed-set.union(*(adj[v] for v in fixed))
    fixed_other=set().union(*(set(r) for k,r in runs.items() if k not in (2,4)))
    longer={long for long,_ in stored_masks(data)}
    domains=set()
    for long in longer:
        occupied=fixed_other|long
        domains.add(frozenset(set(range(256))-occupied-set.union(*(adj[v] for v in occupied))))
    assert len(longer)==348 and domains=={frozenset(domain)}
    words=[]
    def visit(path,occupied):
        if len(path)==1 or path[0]<path[-1]:
            words.append(tuple(path))
        for nxt in sorted((adj[path[-1]] & domain)-occupied):
            if adj[nxt] & occupied == {path[-1]}:
                visit(path+[nxt],occupied|{nxt})
    for v in sorted(domain):
        visit([v],{v})
    # An independent subset census counts connected induced paths of each size.
    order=sorted(domain)
    neighbours=[sum(1<<j for j,w in enumerate(order) if w in adj[v]) for v in order]
    counts=Counter()
    for mask in range(1,1<<len(order)):
        n=mask.bit_count()
        if n==1:
            counts[0]+=1
            continue
        todo=mask
        ends=0
        while todo:
            bit=todo&-todo
            deg=(neighbours[bit.bit_length()-1]&mask).bit_count()
            if not 1<=deg<=2:
                break
            ends+=int(deg==1)
            todo^=bit
        if todo or ends!=2:
            continue
        seen=0
        frontier=mask&-mask
        while frontier:
            bit=frontier&-frontier
            seen|=bit
            frontier=(frontier^bit)|(neighbours[bit.bit_length()-1]&mask&~seen)
        if seen==mask:
            counts[n-1]+=1
    assert counts==Counter(len(w)-1 for w in words)
    three={frozenset(reconstruct(data,i)[4]) for i,s in enumerate(data['states'])
           if i==0 or s['run_index']==4}
    assert len(three)==3
    source=json.loads((HERE/'control/transfers.json').read_bytes())['archive_matches']['records-any/73'][0]['ordered_vertices']
    parts=[list(g) for _,g in groupby(source,lambda v:v>>8)]
    index=next(i for i,p in enumerate(parts) if set(p)==short)
    ports={runs[2][0]+256,runs[2][-1]+256}
    groups={'13':[w for w in words if len(w)==14],
            '12-outside':[w for w in words if len(w)==13 and frozenset(w) not in three]}
    def describe(w):
        remaining=sorted(domain-set(w))
        return dict(vertices=list(w),tips=[w[0],w[-1]],remove=sorted(short-set(w)),add=sorted(set(w)-short),
                    contacts={v:sorted(adj[v]&set(w)) for v in remaining})
    write(HERE/'short-return-73.json',dict(source_state=73,fixed_runs={k:v for k,v in runs.items() if k!=4},
           original_short=runs[4],allowed_sites=order,longer_supports=len(longer),different_domains=len(domains),counts_by_edges=dict(sorted(counts.items())),
           groups={k:[describe(w) for w in ws] for k,ws in groups.items()}))
    if not args.solve:
        return
    ledger=[]
    with TemporaryDirectory() as folder:
        work=Path(folder)
        binaries=rebuild.masks.compilers(work)
        for key,words in groups.items():
            row=dict(ordered_vertices=source,moves=[dict(replacement=list(w),run_index=index,
                     far_ports=sorted(ports|{w[0]+256,w[-1]+256})) for w in words])
            for q in (0,1):
                args.minimum=192
                result=decide(row,args,q,work,binaries)
                ledger.append(dict(group=key,**result))
                write(HERE/'short-return-decisions.json',ledger)
                print(key,q,result['status'],result.get('edges'),flush=True)
                if result.get('edges',0)>=192:
                    return
if __name__=='__main__':
    main()
