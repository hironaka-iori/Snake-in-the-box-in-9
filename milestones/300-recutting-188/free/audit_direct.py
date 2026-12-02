"""Independently certify the 95-plus-one minority-support families in a direct run."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
import sys
from pathlib import Path
from types import SimpleNamespace

from lift import HERE,M,read_sources
sys.path.insert(0,str(M/'245-free-endpoint-reconstruction'))
from degree_proofs import exclusion_tree


NEAR=[sum(1<<(v^(1<<i)) for i in range(9)) for v in range(512)]


def points(bits):
    while bits:
        a=bits&-bits;yield a.bit_length()-1;bits-=a


def certify(q,off):
    base=sum(1<<v for v in q[off::2])
    assert base.bit_count()==95
    parity=q[off].bit_count()%2
    cells=[0]*10
    for v in range(512):
        if v.bit_count()%2!=parity:
            cells[(NEAR[v]&base).bit_count()]|=1<<v
    counts=Counter();proofs=[]
    for x in range(512):
        if x.bit_count()%2!=parity or base>>x&1:continue
        support=base|1<<x
        single=(cells[1]&~NEAR[x])|(cells[0]&NEAR[x])
        pairs=(cells[2]&~NEAR[x])|(cells[1]&NEAR[x])
        # A pair touching the added vertex must have been a singleton before.
        if pairs&NEAR[x]==0:counts['isolated_added']+=1;continue
        edges=set();ports=set();leaves=set();failure=None
        for v in points(support):
            labels=NEAR[v]&pairs
            if labels==0:failure='isolated';break
            good=bool(NEAR[v]&single)
            if good:ports.add(v)
            adj=0
            for z in points(labels):adj|=NEAR[z]&support
            adj^=1<<v
            if adj.bit_count()==1:
                leaves.add(v)
                if not good or len(leaves)>2:failure='forced_endpoints';break
            edges.update((v,w) for w in points(adj) if v<w)
        if failure:counts[failure]+=1;continue
        if len(ports)<2:counts['fewer_than_two_ends']+=1;continue
        counts['passed']+=1
        vs=list(points(support))+[512]
        all_edges=sorted(edges|{(v,512) for v in ports})
        tree,stats=exclusion_tree(vs,all_edges)
        proofs.append(dict(add=x,tree=tree,statistics=stats))
    return counts,proofs


def main(args):
    inp=HERE/args.input;r=json.loads(inp.read_bytes());settings=r['settings']
    assert settings['target']==192 and settings['profiles']=='0:1' and not r['new_shapes']
    paths,refs,hashes=read_sources(SimpleNamespace(source=settings['source'],parents=settings['parents']))
    assert refs==r['parents'] and hashes==r['sources']
    checks={};decisions=[];totals=Counter();cache={}
    for i,off,drop,add,n,m in r['completed_families']:
        assert (drop,add,n)==(0,1,161)
        key=tuple(sorted(paths[i][off::2]))
        if key not in cache:
            c,proofs=certify(paths[i],off);cache[key]=(c,proofs)
            for p in proofs:decisions.append(dict(parent=i,offset=off,**p))
        c,proofs=cache[key]
        assert sum(c.values())==161 and c['passed']==m
        totals.update(c);checks[f'{i}-{off}']=dict(c)
    report=dict(source_sha256=sha256(inp.read_bytes()).hexdigest(),completed_families=len(checks),
                distinct_original_supports=len(cache),counts=totals,per_family=checks,trees=decisions)
    (HERE/args.output).write_text(json.dumps(report,separators=(',',':'))+'\n',encoding='utf8')
    print(len(checks),'families independently verified',dict(totals),'trees',len(decisions))


if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--input',default='direct-192.json')
    a.add_argument('--output',default='direct-192-audit.json');main(a.parse_args())
