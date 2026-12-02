"""Release one genuinely original site from a near-feasible fixed-parity support."""
import argparse
from collections import Counter
import csv
import gzip
from io import StringIO
import json
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic
from types import SimpleNamespace
from zipfile import ZipFile

from double import exclusion_tree,groups
from lift import HERE,M,ROOT,CSC,archive,graph,lifts,orders,shape,valid


def old_windows():
    old=M/'299-generated-facets';paths=[]
    for f,field in [(M/'298-facet-reconstruction/join/extended-189-harvest64.json','distinct_snakes'),
                    *((p,'paths') for p in sorted(old.glob('joins-189-*.json'))),
                    (old/'g2-joins-189-0-12918-100000.json','paths'),
                    *((p,'paths') for p in sorted((old/'generations').glob('level-*.json')))]:
        paths.extend(r['path'] for r in json.loads(f.read_bytes())[field])
    with ZipFile(ROOT/'work/record_snakes.csv.zip') as z:
        table=csv.DictReader(StringIO(z.read('snakes_dim9_190.csv').decode()))
        paths.extend(list(map(int,r['vertices'].split())) for r in table)
    paths.extend(r['vertex_sequence'] for r in json.loads((ROOT/'work/bank9.json').read_bytes()))
    return {shape(q[i:i+189]) for q in paths for i in range(len(q)-188)}


def seed_bank():
    direct=json.loads((HERE/'direct-192-audit.json').read_bytes());paired=json.loads((HERE/'double-192.json').read_bytes())
    parents,refs,_,sets,origins=groups(SimpleNamespace(**paired['settings']))
    masks=[sum(1<<v for v in s) for s in sets]
    windows=old_windows()
    outside=[len(q)==189 and shape(q) not in windows for q in parents]
    valuable=[any(outside[i] for i,off in g) for g in origins]
    seeds={}
    def add(full,tree):
        mask=sum(1<<v for v in full)
        row=seeds.setdefault(mask,dict(sites=sorted(full),conflicts=Counter(),difficult=0))
        def visit(n):
            if len(n)==4:
                row['difficult']+=1;visit(n[2]);visit(n[3])
            elif len(n)>1 and isinstance(n[1],int) and n[1]<512:row['conflicts'][n[1]]+=1
        visit(tree)
    for r in direct['trees']:
        add(set(parents[r['parent']][r['offset']::2])|{r['add']},r['tree'])
    with gzip.open(HERE/'double-192-trees.jsonl.gz','rt',encoding='utf8') as f:
        for line in f:
            i,x,y,tree=json.loads(line);add(set(sets[i])|{x,y},tree)
    for mask,row in seeds.items():
        base=[i for i,m in enumerate(masks) if m&mask==m]
        assert base
        row['origins']=base
        permitted=set().union(*(set(sets[i]) for i in base))
        score=lambda v:sum(n*(8 if u==v else 2 if (u^v).bit_count()==2 else 0) for u,n in row['conflicts'].items())
        row['release']=sorted(permitted,key=lambda v:(-score(v),v))
        row['outside']=any(valuable[i] for i in base)
        del row['conflicts']
    assert Counter(len(r['sites']) for r in seeds.values())=={96:327,97:185}
    ordered=sorted(seeds.values(),key=lambda r:(not r['outside'],-r['difficult'],-len(r['sites']),r['sites']))
    return ordered,parents,refs,sets,origins


def main(args):
    seeds,parents,refs,bases,origins=seed_bank();known,_=archive()
    selected=list(range(len(seeds)))[:args.seeds or None]
    out=HERE/args.output
    proofs=out.with_name(out.stem+'-trees.jsonl.gz')
    found={};controls={};seen=set();totals=Counter();classes={};stop=None
    with TemporaryDirectory(prefix='snake300-exchange-') as tmp:
        work=Path(tmp);native=work/'Support.cs';exe=work/'ex.exe';files=work/'inputs'
        # Add a second entry point while preserving the filed filter's source hash.
        old=(HERE/'Support.cs').read_text();assert old.count('class Support {')==1
        native.write_text(old.replace('class Support {','partial class Support {'),encoding='utf8')
        subprocess.run([CSC,'/nologo','/optimize+','/main:ExchangeDriver','/out:'+str(exe),native,HERE/'Exchange.cs'],check=True)
        with files.open('w',encoding='ascii') as f:
            for i in selected:
                s=seeds[i];print(i,','.join(map(str,s['sites'])),','.join(map(str,s['release'])),file=f)
        end=monotonic()+args.seconds
        with gzip.open(proofs,'wt',encoding='utf8',compresslevel=4) as proof,subprocess.Popen(
            [exe,files,str(args.target),str(args.drop),str(args.add)],stdout=subprocess.PIPE,text=True) as proc:
            for line in proc.stdout:
                t=line.split();i=int(t[1]);s=seeds[i]
                if t[0]=='F':
                    n,m=map(int,t[2:]);classes[i]=[n,m];totals['completed_exchanges']+=n
                else:
                    assert t[0]=='C'
                    v,w=map(int,t[2:]);S=(set(s['sites'])-{v})|{w}
                    key=sum(1<<u for u in S)
                    if key in seen:totals['repeated_survivors']+=1
                    else:
                        seen.add(key);pairs,single=graph(S)
                        need=max(0,args.target-2*(len(S)-1))
                        examine=True
                        if args.target==192:
                            vs=sorted(S)+[512];eligible=[u for u in S if need==0 or single[u]]
                            edges=sorted([*pairs,*((u,512) for u in eligible)])
                            try:
                                tree,st=exclusion_tree(vs,edges);examine=False
                                print(json.dumps([i,v,w,tree],separators=(',',':')),file=proof)
                                totals['certified_graphs']+=1;totals['certificate_nodes']+=st['nodes']
                            except RuntimeError as error:
                                assert str(error)=='Branch budget reached';totals['long_graphs']+=1
                            except ValueError as error:assert str(error)=='Connected two-factor exists'
                        if examine:
                            stream,st=orders(S,pairs,single,need,args.nodes)
                            g=next(j for j in s['origins'] if v in bases[j]);p,off=origins[g][0]
                            donor=set(parents[p]);rng=random.Random(key+args.seed)
                            for k,order in enumerate(stream):
                                totals['orders']+=1
                                for path in lifts(order,pairs,single,donor,args.target,args.labels,rng):
                                    code=shape(path);edges=len(path)-1
                                    if code in known:
                                        totals['archive_'+str(edges)]+=1
                                        if edges not in controls:
                                            valid(path,9);controls[edges]=dict(seed=i,removed=v,added=w,path=path)
                                        continue
                                    if code in found:continue
                                    valid(path,9);assert v in parents[p][off::2] and v not in S and w in S
                                    record=dict(seed=i,source=refs[p],offset=off,original_group=g,removed=v,added=w,
                                                support=sorted(S),edges=edges,path=path)
                                    found[code]=record
                                    print('new shape',edges,'edges',i,v,w,flush=True)
                                    if edges>=192:
                                        (HERE/'longer-snake.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf8')
                                        stop='record';break
                                    if len(found)>=args.novel:stop='new shape quota';break
                                if stop or k+1>=args.orders:break
                            totals['bounded_hamilton_nodes']+=st['nodes'];totals['node_caps']+=st['cutoff']
                if stop or monotonic()>=end:
                    stop=stop or 'time'
                    if proc.poll() is None:proc.terminate()
                    break
            else:
                if proc.wait():raise RuntimeError('Incremental exchange enumeration failed')
    result=dict(settings=vars(args),stop=stop or 'scheduled seeds exhausted',seed_count=len(seeds),
                seeds=seeds,completed=classes,unique_survivors=len(seen),totals=totals,
                controls=controls,new_shapes=list(found.values()))
    out.write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='utf8')
    print(result['stop'],len(classes),'completed seeds',dict(totals),len(found),'new shapes',flush=True)


if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--target',type=int,choices=[190,192],default=192)
    a.add_argument('--seeds',type=int,default=0);a.add_argument('--drop',type=int,default=0);a.add_argument('--add',type=int,default=0)
    a.add_argument('--nodes',type=int,default=25000);a.add_argument('--orders',type=int,default=20)
    a.add_argument('--labels',type=int,default=48);a.add_argument('--novel',type=int,default=16)
    a.add_argument('--seconds',type=int,default=90);a.add_argument('--seed',type=int,default=300)
    a.add_argument('--output',default='exchange-192.json');main(a.parse_args())
