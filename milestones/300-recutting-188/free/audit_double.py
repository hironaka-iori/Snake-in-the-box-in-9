"""Independently replay Hamiltonian trees and check every candidate pair by toggling labels."""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace

from double import HERE,CSC,groups


NEAR=[sum(1<<(v^(1<<j)) for j in range(9)) for v in range(512)]


def members(bits):
    while bits:
        bit=bits&-bits;yield bit.bit_length()-1;bits^=bit


def replay(support,tree,two_private_ends=False):
    # Reconstruct the projected edge set by intersecting each cube
    # neighbourhood with the whole final 97-set.
    vertices=list(members(support))+[512]
    eligible=set()
    edges=set()
    for n in NEAR:
        m=n&support
        if m.bit_count()==2:edges.add(tuple(members(m)))
        elif m.bit_count()==1:eligible.add(m.bit_length()-1)
    edges.update((v,512) for v in (eligible if two_private_ends else vertices[:-1]))
    edges=sorted(edges);lookup={e:1<<i for i,e in enumerate(edges)}
    inc={v:0 for v in vertices}
    for (u,v),b in lookup.items():inc[u]|=b;inc[v]|=b
    def colours(mask):
        parents={v:v for v in vertices}
        def root(v):
            while parents[v]!=v:
                parents[v]=parents[parents[v]];v=parents[v]
            return v
        for i in members(mask):
            u,v=edges[i];a=root(u);b=root(v);parents[a]=b
        return {v:root(v) for v in vertices}
    nodes=0
    def check(node,available,chosen):
        nonlocal nodes
        nodes+=1
        while True:
            removed=added=0
            for adj in inc.values():
                free=adj&available;fixed=adj&chosen
                if free.bit_count()<2 or fixed.bit_count()>2:return
                if free.bit_count()==2:added|=free
                if fixed.bit_count()==2:removed|=free^fixed
            if (chosen|added)&removed:return
            new=(available&~removed,chosen|added)
            if new==(available,chosen):break
            available,chosen=new
        if len(set(colours(available).values()))>1:return
        comp=colours(chosen);sizes=Counter(comp.values());ends=Counter()
        for v,a in comp.items():
            if (chosen&inc[v]).bit_count()<2:ends[a]+=1
        if any(sizes[a]<len(vertices) and ends[a]==0 for a in sizes):return
        assert len(node)==4 and isinstance(node[0],int)
        u,v,left,right=node;edge=lookup[tuple(sorted((u,v)))]
        if not available&edge:check(right,available,chosen);return
        if chosen&edge:check(left,available,chosen);return
        check(left,available,chosen|edge);check(right,available^edge,chosen)
    check(tree,(1<<len(edges))-1,0)
    return nodes


def crosses(base,x,y):
    # A final private pair between an old vertex and an added one must
    # use an opposite label touching exactly one added site and one old site.
    return any((NEAR[z]&base).bit_count()==1 for z in members(NEAR[x]^NEAR[y]))


def main(args):
    src=HERE/args.input;r=json.loads(src.read_bytes())
    parents,refs,hashes,sites,origins=groups(SimpleNamespace(**r['settings']))
    assert refs==r['parents'] and hashes==r['source_sha256'] and origins==r['group_origins']
    family={int(k):v for k,v in r['completed_families'].items()}
    cert=src.with_name(src.stem+'-trees.jsonl.gz')
    assert sha256(cert.read_bytes()).hexdigest()==r['tree_sha256']
    base=[sum(1<<v for v in grp) for grp in sites]
    proof_keys=set();opens=set();nodes=0
    with gzip.open(cert,'rt',encoding='utf8') as fin:
        for line in fin:
            i,x,y,tree=json.loads(line);key=base[i]|1<<x|1<<y
            assert key.bit_count()==97 and key not in proof_keys and key not in opens
            if tree is None:opens.add(key)
            else:
                nodes+=replay(key,tree);proof_keys.add(key)
    good=Counter();extra=Counter();totals=Counter()
    ordered=sorted(family)
    with TemporaryDirectory(prefix='snake300-majority-replay-') as tmp:
        work=Path(tmp);exe=work/'audit.exe';data=work/'parents'
        with data.open('w',encoding='ascii') as out:
            for i in ordered:
                k,off=origins[i][0];print(','.join(map(str,parents[k])),file=out)
        subprocess.run([CSC,'/nologo','/optimize+','/out:'+str(exe),HERE/'Support.cs'],check=True)
        cmd=[exe,data,'0:2','0','300','192']
        with subprocess.Popen(list(map(str,cmd)),stdout=subprocess.PIPE,text=True) as proc:
            for line in proc.stdout:
                s=line.split();i=ordered[int(s[1])];off=int(s[2])
                if off!=origins[i][0][1]:continue
                if s[0]=='C':
                    _,x,y=map(int,s[3:]);key=base[i]|1<<x|1<<y
                    if crosses(base[i],x,y):
                        assert key in proof_keys or key in opens
                        good[i]+=1
                    else:extra[i]+=1
                else:
                    assert s[0]=='F'
                    d,a,n,passed=map(int,s[3:])
                    assert (d,a,n)==(0,2,12880) and passed==good[i]+extra[i] and good[i]==family[i][-1]
                    totals[i]=n
            if proc.wait():raise RuntimeError('Independent incremental filter failed')
    assert set(totals)==set(family)
    result=dict(source_sha256=sha256(src.read_bytes()).hexdigest(),groups=len(family),proposed_97_sets=sum(totals.values()),
                surviving_pairs=sum(good.values()),extra_separated_new_sites=sum(extra.values()),trees=len(proof_keys),
                tree_nodes_visited=nodes,open_supports=len(opens),scope=r['completed_labelled_by_parent_edges'])
    (HERE/args.output).write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
    print(result,flush=True)


if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--input',default='double-192.json')
    a.add_argument('--output',default='double-192-audit.json');main(a.parse_args())
