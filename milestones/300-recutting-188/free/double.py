"""Search all double enlargements of each distinct 95-site original majority."""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
import random
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

from lift import HERE,M,CSC,graph,lifts,orders,read_sources,valid
sys.path.insert(0,str(M/'245-free-endpoint-reconstruction'))
from degree_proofs import exclusion_tree


def groups(args):
    parents,refs,hashes=read_sources(args)
    grouped={}
    for i,q in enumerate(parents):
        for off in (0,1):
            sites=tuple(sorted(q[off::2]))
            if len(sites)==95:grouped.setdefault(sites,[]).append([i,off])
    return parents,refs,hashes,list(grouped),list(grouped.values())


def augmented(S):
    pairs,single=graph(S)
    return pairs,single,sorted(S)+[512],sorted([*pairs,*((v,512) for v in S)])


def main(args):
    parents,refs,hashes,sites,origins=groups(args)
    first=args.start;last=min(args.end or len(sites),len(sites))
    assert 0<=first<last<=len(sites)
    families={};counts=Counter();decided=set();unknown=set();positive=None;partial=Counter()
    base=HERE/args.output;cert=base.with_name(base.stem+'-trees.jsonl.gz')
    with TemporaryDirectory(prefix='snake300-majority-') as tmp:
        from pathlib import Path
        work=Path(tmp);data=work/'groups';exe=work/'pairs.exe'
        with data.open('w',encoding='ascii') as f:
            for s in sites[first:last]:print(','.join(map(str,s)),file=f)
        code=HERE/'MajorityPairs.cs'
        subprocess.run([CSC,'/nologo','/optimize+','/out:'+str(exe),code],check=True)
        deadline=monotonic()+args.seconds
        with gzip.open(cert,'wt',encoding='utf8',compresslevel=4) as proof, subprocess.Popen([exe,data],stdout=subprocess.PIPE,text=True) as proc:
            for line in proc.stdout:
                fields=line.split();i=first+int(fields[1])
                if fields[0]=='F':
                    cs=list(map(int,fields[2:]));assert sum(cs)==12880
                    families[i]=cs;counts['completed_distinct_supports']+=12880
                    assert partial[i]==cs[-1]
                else:
                    assert fields[0]=='C'
                    partial[i]+=1;x,y=map(int,fields[2:]);S=set(sites[i])|{x,y}
                    key=sum(1<<v for v in S)
                    if key not in decided and key not in unknown:
                        pairs,single,vs,edges=augmented(S)
                        try:
                            tree,stats=exclusion_tree(vs,edges)
                        except RuntimeError as error:
                            assert str(error)=='Branch budget reached'
                            unknown.add(key);counts['hamilton_limit']+=1
                            tree=None
                        except ValueError as error:
                            assert str(error)=='Connected two-factor exists'
                            stream,_=orders(S,pairs,single,0,2000000)
                            order=next(stream)
                            path=next(lifts(order,pairs,single,set(parents[origins[i][0][0]]),192,1,random.Random(300)))
                            valid(path,9);assert len(path)>=193
                            positive=dict(group=i,adds=[x,y],edges=len(path)-1,path=path)
                            (HERE/'longer-snake.json').write_text(json.dumps(positive,indent=2)+'\n',encoding='utf8')
                            tree=None
                        if tree is not None:
                            decided.add(key);counts['trees']+=1;counts['tree_nodes']+=stats['nodes']
                        print(json.dumps([i,x,y,tree],separators=(',',':')),file=proof)
                if positive or monotonic()>=deadline:
                    if proc.poll() is None:proc.terminate()
                    break
            else:
                if proc.wait():raise RuntimeError('Native pair filter failed')
    by_source=Counter()
    for i in families:
        for n,off in origins[i]:by_source['188' if len(parents[n])==189 else '189']+=1
    result=dict(settings=vars(args),source_sha256=hashes,parents=refs,distinct_original_sets=len(sites),
                group_origins=origins,completed_families=families,count_fields=['no_old_to_new_edge','isolated_new',
                'isolated_old','too_many_leaves','passed'],completed_labelled_by_parent_edges=by_source,
                totals=counts,unresolved_distinct_majorities=len(unknown),witness=positive,
                filter_sha256=sha256(code.read_bytes()).hexdigest(),tree_sha256=sha256(cert.read_bytes()).hexdigest())
    base.write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='utf8')
    print(len(families),'complete out of',last-first,dict(counts),'open',len(unknown),'record',bool(positive),flush=True)


if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--source',action='append',default=None)
    a.add_argument('--parents',type=int,default=0);a.add_argument('--start',type=int,default=0)
    a.add_argument('--end',type=int);a.add_argument('--seconds',type=float,default=160)
    a.add_argument('--output',default='double-192.json');main(a.parse_args())
