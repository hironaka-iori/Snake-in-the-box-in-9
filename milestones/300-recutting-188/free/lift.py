"""Interleave a Hamiltonian path of a parity support with its private cube labels."""
import argparse
from array import array
from collections import Counter,defaultdict
import csv
import gzip
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
M=HERE.parent.parent
ROOT=M.parent
PREV=M/'299-generated-facets/free/descent188'
sys.path.insert(0,str(M/'297-bridge-48'))
from patch_audit import CSC,valid


def shape(path):
    def code(q):
        table={}
        return bytes(table.setdefault(v^w,len(table)) for v,w in zip(q,q[1:]))
    return min(code(path),code(path[::-1]))


def source_rows(file):
    if file.name.endswith('.jsonl.gz'):
        with gzip.open(file,'rt',encoding='utf8') as f:
            for line in f:yield json.loads(line)
        return
    if file.suffix!='.gz':
        data=json.loads(file.read_bytes())
        yield from (data['paths'] if isinstance(data,dict) else data)
        return
    # Round 300 stores the path array before the large facet field. Read each
    # path object separately and finish before decoding any facet occupancies.
    decoder=json.JSONDecoder()
    with gzip.open(file,'rt',encoding='utf8') as f:
        key='"paths":[';buf=''
        while key not in buf:
            chunk=f.read(32768)
            if not chunk:raise ValueError('Missing path array in compressed ledger')
            buf=buf[-len(key):]+chunk
        buf=buf.split(key,1)[1]
        while True:
            buf=buf.lstrip(' ,\r\n\t')
            if buf.startswith(']'):return
            try:row,k=decoder.raw_decode(buf)
            except json.JSONDecodeError:
                extra=f.read(32768)
                if not extra:raise ValueError('Truncated compressed path record')
                buf+=extra;continue
            yield row;buf=buf[k:]


def read_sources(args):
    sources=[(HERE/p).resolve() for p in args.source] if args.source else [
        PREV/'return-189-0-22963-0.json',PREV/'parents-0-22526-64.json']
    paths=[];refs=[];known=set();hashes={}
    for p in sources:
        name=p.relative_to(ROOT).as_posix()
        digest=sha256()
        with p.open('rb') as f:
            for part in iter(lambda:f.read(262144),b''):digest.update(part)
        hashes[name]=digest.hexdigest()
        for j,r in enumerate(source_rows(p)):
            q=r['path'] if isinstance(r,dict) else r
            if len(q) not in (189,190):continue
            key=shape(q)
            if key in known:continue
            known.add(key);paths.append(array('H',q));refs.append([name,j])
    if args.parents:paths,refs=paths[:args.parents],refs[:args.parents]
    for q in paths:
        pos={v:i for i,v in enumerate(q)}
        assert len(pos)==len(q) and all(0<=v<512 for v in q)
        assert all((v^w).bit_count()==1 for v,w in zip(q,q[1:]))
        assert all(abs(pos.get(v^(1<<j),k)-k)<=1 for k,v in enumerate(q) for j in range(9))
    return paths,refs,hashes


def archive():
    with ZipFile(ROOT/'work/record_snakes.csv.zip') as z:
        raw=z.read('snakes_dim9_190.csv')
    known={shape(list(map(int,r['vertices'].split()))) for r in csv.DictReader(StringIO(raw.decode()))}
    record=(ROOT/'work/bank9.json').read_bytes()
    known.update(shape(r['vertex_sequence']) for r in json.loads(record))
    assert len(known)==1173
    return known,[sha256(raw).hexdigest(),sha256(record).hexdigest()]


def graph(S):
    contacts=defaultdict(list)
    for v in sorted(S):
        for j in range(9):contacts[v^(1<<j)].append(v)
    pairs=defaultdict(list);single=defaultdict(list)
    for w,group in contacts.items():
        if len(group)==1:single[group[0]].append(w)
        if len(group)==2:pairs[tuple(group)].append(w)
    return pairs,single


def orders(S,pairs,single,need,limit):
    # For the one-terminal case filtering a completed order preserves completeness.
    # Degree two at the extra vertex selects both ends of the Hamiltonian path.
    s=sorted(S);ports=[v for v in s if need<2 or single[v]]
    edges=sorted(pairs)+[(v,512) for v in ports]
    vs=s+[512];incident={v:0 for v in vs}
    for i,(u,v) in enumerate(edges):
        b=1<<i;incident[u]|=b;incident[v]|=b
    stats=Counter()
    def visit(av,req):
        if stats['nodes']>=limit:
            stats['cutoff']=1;return
        stats['nodes']+=1
        while True:
            before=av,req
            for v in vs:
                ns=incident[v];possible=av&ns;must=req&ns
                left=possible.bit_count();right=must.bit_count()
                if left<2 or right>2:return
                if left==2:req|=possible
                elif right==2:av&=~(possible^must)
            if before==(av,req):break
        def component(start,bits):
            queue=[start];seen={start}
            for v in queue:
                ns=incident[v]&bits
                while ns:
                    b=ns&-ns;ns^=b;u,w=edges[b.bit_length()-1];other=u^w^v
                    if other not in seen:queue.append(other);seen.add(other)
            return seen
        if len(component(512,av))<len(vs):return
        rest=set(vs)
        while rest:
            group=component(next(iter(rest)),req);rest-=group
            if len(group)<len(vs) and all((incident[v]&req).bit_count()==2 for v in group):return
        free=av^req
        if not free:
            u=512;prev=-1;order=[]
            while True:
                opts=incident[u]&req
                while opts:
                    b=opts&-opts;opts^=b;a,c=edges[b.bit_length()-1];w=a^c^u
                    if w!=prev:break
                if w==512:break
                order.append(w);prev,u=u,w
            assert len(order)==len(s)
            if bool(single[order[0]])+bool(single[order[-1]])>=need:yield order
            return
        branch=min((incident[v]&free for v in vs if incident[v]&free),key=int.bit_count)
        b=branch&-branch
        yield from visit(av,req|b)
        if not stats['cutoff']:yield from visit(av^b,req)
    return visit((1<<len(edges))-1,0),stats


def lifts(order,pairs,single,donor,target,limit,rng):
    opts=[sorted(pairs[tuple(sorted((v,w)))],key=lambda x:(x not in donor,x)) for v,w in zip(order,order[1:])]
    bits=[i for i,ls in enumerate(opts) if len(ls)>1]
    count=1<<len(bits)
    masks=list(range(count)) if count<=limit else list(dict.fromkeys(
        [0,count-1]+[1<<i for i in range(min(len(bits),limit//3))]+[rng.getrandbits(len(bits)) for _ in range(limit)]))[:limit]
    left=single[order[0]];right=single[order[-1]]
    ends=sorted(((a,b) for a in [None,*left] for b in [None,*right]),
                key=lambda t:(-(int(t[0] is not None)+int(t[1] is not None)),str(t)))
    for m in masks:
        connectors=[ls[0] for ls in opts]
        for j,i in enumerate(bits):connectors[i]=opts[i][(m>>j)&1]
        q=[order[0]]
        for v,w in zip(connectors,order[1:]):q.extend((v,w))
        for a,b in ends:
            if len(q)-1+int(a is not None)+int(b is not None)<target:continue
            yield ([] if a is None else [a])+q+([] if b is None else [b])


def main(args):
    paths,refs,hashes=read_sources(args);known,archive_hashes=archive()
    out=HERE/args.output
    counts=Counter();families=[];novel={};seen=set();stop=None;pending=Counter()
    with TemporaryDirectory(prefix='snake300-parity-') as tmp:
        work=Path(tmp);exe=work/'support.exe';inputs=work/'parents'
        subprocess.run([CSC,'/nologo','/optimize+','/out:'+str(exe),HERE/'Support.cs'],check=True)
        with inputs.open('w',encoding='ascii') as f:
            for q in paths:print(','.join(map(str,q)),file=f)
        end=monotonic()+args.seconds
        cmd=[exe,inputs,args.profiles,args.cap,args.seed,args.target]
        with subprocess.Popen(list(map(str,cmd)),stdout=subprocess.PIPE,text=True) as proc:
            for line in proc.stdout:
                t=line.split()
                if t[0]=='F':
                    num,offset,drop,add,n,m=map(int,t[1:])
                    families.append([num,offset,drop,add,n,m]);counts['completed_supports']+=n
                else:
                    assert t[0]=='C'
                    num,offset,omitted,*extras=map(int,t[1:])
                    q=paths[num];S=set(q[offset::2])
                    if omitted>=0:S.remove(omitted)
                    S.update(extras);key=sum(1<<v for v in S)
                    pending[num,offset]+=1
                    if key in seen:counts['duplicate_passes']+=1
                    else:
                        seen.add(key);counts['distinct_surviving_supports']+=1
                        pairs,single=graph(S);need=max(0,args.target-2*(len(S)-1))
                        orderings,stats=orders(S,pairs,single,need,args.nodes)
                        rng=random.Random(args.seed+key)
                        for number,order in enumerate(orderings):
                            counts['hamilton_orders']+=1
                            for p in lifts(order,pairs,single,set(q),args.target,args.labels,rng):
                                counts['concrete_lifts']+=1;w=shape(p)
                                if w in known:counts['archived_lifts']+=1;continue
                                if w in novel:continue
                                valid(p,9)
                                row=dict(parent=refs[num],parent_index=num,offset=offset,omitted=omitted,
                                         additions=extras,support=sorted(S),edges=len(p)-1,path=p)
                                novel[w]=row
                                print('New',row['edges'],'edges, parent',num,flush=True)
                                if len(p)>=193:
                                    (HERE/'longer-snake.json').write_text(json.dumps(row,indent=2)+'\n',encoding='utf8')
                                    stop='verified record';break
                                if len(novel)>=args.novel:stop='new shape quota';break
                            if stop:break
                            if number+1>=args.orders:
                                counts['order_caps']+=1;break
                            if monotonic()>=end:stop='time';break
                        counts['hamilton_nodes']+=stats['nodes'];counts['node_caps']+=stats['cutoff']
                if stop or monotonic()>=end:
                    stop=stop or 'time'
                    if proc.poll() is None:proc.terminate()
                    break
            else:
                if proc.wait():raise RuntimeError('Native support enumeration failed')
    result=dict(settings=vars(args),sources=hashes,parents=refs,source_archive_sha256=archive_hashes,
                native_sha256=sha256((HERE/'Support.cs').read_bytes()).hexdigest(),stop=stop or 'all scheduled profiles',
                totals=counts,family_fields=['parent','offset','deletions','additions','examined','passed_private_label_filter'],
                completed_families=families,new_shapes=list(novel.values()))
    out.write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='utf8')
    print(result['stop'],dict(counts),len(novel),'new shapes',flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--source',action='append');ap.add_argument('--parents',type=int,default=0)
    ap.add_argument('--target',type=int,choices=[190,191,192],default=192)
    ap.add_argument('--profiles',default='0:1,0:2,1:2');ap.add_argument('--cap',type=int,default=16000)
    ap.add_argument('--nodes',type=int,default=1500);ap.add_argument('--orders',type=int,default=12)
    ap.add_argument('--labels',type=int,default=40);ap.add_argument('--novel',type=int,default=16)
    ap.add_argument('--seconds',type=int,default=40);ap.add_argument('--seed',type=int,default=300)
    ap.add_argument('--output',default='lift-192.json');main(ap.parse_args())
