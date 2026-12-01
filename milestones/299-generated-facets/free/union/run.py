"""Search arbitrary induced paths in unions of two explicitly placed parent paths."""
import argparse
from collections import Counter, defaultdict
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
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
ROUND=HERE.parent.parent
M=ROUND.parent
ROOT=M.parent
OLD=M/'298-facet-reconstruction'
sys.path.insert(0,str(M/'297-bridge-48'))
from patch_audit import CSC,valid


def vertices(mask):
    while mask:
        b=mask&-mask
        yield b.bit_length()-1
        mask-=b


def normal(q):
    def direction(path):
        labels={};result=[0]
        for u,v in zip(path,path[1:]):
            b=labels.setdefault(u^v,1<<len(labels))
            result.append(result[-1]^b)
        return result
    return min(direction(q),direction(q[::-1]))


def source_bank(mode):
    sha={};locators=[];masks=[];archive=[];index={}
    def note(path,raw):
        key=path.relative_to(ROOT).as_posix()
        sha[key]=sha256(raw).hexdigest()
        return key
    def store(q,origin,known):
        if len(q)<190:return
        assert len(q)<193
        if mode=='normal':q=normal(q)
        pos={v:i for i,v in enumerate(q)}
        assert len(pos)==len(q) and all(0<=v<512 for v in q)
        assert all((v^w).bit_count()==1 for v,w in zip(q,q[1:]))
        assert all(abs(pos.get(v^(1<<a),j)-j)<=1 for j,v in enumerate(q) for a in range(9))
        s=sum(1<<v for v in q)
        if s in index:
            if known:archive[index[s]]=True
            return
        index[s]=len(masks);masks.append(s);locators.append(origin);archive.append(known)
    def rows(path,field,known,mirror=False):
        raw=path.read_bytes();key=note(path,raw)
        for i,r in enumerate(json.loads(raw)[field]):
            q=r['path'];store(q,[key,field,i,0],known)
            if mirror and mode=='literal':store([v^256 for v in q],[key,field,i,256],known)
    rows(OLD/'join/extended-189-harvest64.json','distinct_snakes',False)
    for p in sorted(ROUND.glob('joins-189-*.json')):rows(p,'paths',False)
    rows(OLD/'join/extended-191-census.json','distinct_snakes',True)
    for t in (190,191):
        rows(OLD/f'join_audit/extended-census-{t}-0-8278.json','witnesses',True,True)
    for p in sorted((ROUND/'return').glob('*-primary.json')):
        rows(p,'witnesses',False)
    raw=(ROOT/'work/bank9.json').read_bytes();key=note(ROOT/'work/bank9.json',raw)
    for i,r in enumerate(json.loads(raw)):store(r['vertex_sequence'],[key,'vertex_sequence',i,0],True)
    zipfile=ROOT/'work/record_snakes.csv.zip';member='snakes_dim9_190.csv'
    with ZipFile(zipfile) as z:raw=z.read(member)
    key=note(zipfile,zipfile.read_bytes());sha[key+'!'+member]=sha256(raw).hexdigest()
    for i,r in enumerate(csv.DictReader(StringIO(raw.decode()))):
        store(list(map(int,r['vertices'].split())),[key,member,i,0],True)
    return masks,locators,archive,sha


def choose(args,masks,archive):
    even=sum(1<<v for v in range(512) if v.bit_count()%2==0)
    sequence=list(range(len(masks)));random.Random(args.seed).shuffle(sequence)
    by_group=defaultdict(dict);pairs=Counter();overflow=set()
    for k,i in enumerate(sequence):
        a=masks[i]
        for j in sequence[:k]:
            union=a|masks[j];size=union.bit_count()
            if not args.low<=size<=args.high:continue
            count=(union&even).bit_count()
            if 2*min(count,size-count)+1<args.target+1:continue
            group=(size,int(archive[i])+int(archive[j]))
            pairs[group]+=1
            bucket=by_group[group]
            if union in bucket:continue
            if args.cap and len(bucket)>=args.cap:overflow.add(group);continue
            bucket[union]=(i,j)
    selected={}
    for group in sorted(by_group):
        for u,pair in by_group[group].items():selected.setdefault(u,pair)
    return selected,{f'{s}-{c}':v for (s,c),v in sorted(pairs.items())},sorted(overflow)


def main(args):
    assert args.target+1<=args.low<=args.high<2*(args.target+1)
    masks,refs,archive,hashes=source_bank(args.orientation)
    selected,pair_counts,overflow=choose(args,masks,archive)
    unions=list(selected);pairs=list(selected.values());del selected
    print('Parent placements',len(masks),'pair domains',len(pairs),flush=True)
    prefix=HERE/args.output
    states={};witness=None
    with TemporaryDirectory(prefix='snake299-union-') as tmp:
        work=Path(tmp);exe=work/'union.exe';data=work/'jobs'
        subprocess.run([CSC,'/nologo','/optimize+','/out:'+str(exe),HERE/'Union.cs'],check=True)
        with data.open('w',encoding='ascii') as f:
            for i,u in enumerate(unions):print(i,','.join(map(str,vertices(u))),file=f)
        with subprocess.Popen([exe,data,str(args.target),str(args.nodes),str(args.seconds)],stdout=subprocess.PIPE,text=True) as proc:
            for line in proc.stdout:
                n,code,visits,slack,word=line.split();i=int(n)
                assert i not in states
                states[i]=(int(code),int(visits),int(slack))
                if code=='1':
                    q=list(map(int,word.split(',')));valid(q,9)
                    assert len(q)>args.target and all((unions[i]>>v)&1 for v in q)
                    a,b=pairs[i]
                    witness=dict(case=i,indices=[a,b],sources=[refs[a],refs[b]],orientation=args.orientation,
                                 edges=len(q)-1,path=q,union_vertices=list(vertices(unions[i])))
                    prefix.with_name(prefix.name+'-witness.json').write_text(json.dumps(witness,indent=2)+'\n',encoding='utf8')
            if proc.wait():raise RuntimeError('Union search failed')
    decisions=prefix.with_name(prefix.name+'-decisions.json.gz')
    compact=[[a,b,*states.get(i,(3,0,-1))] for i,(a,b) in enumerate(pairs)]
    with decisions.open('wb') as raw,gzip.GzipFile(fileobj=raw,mode='wb',mtime=0) as compressed:
        compressed.write(json.dumps(compact,separators=(',',':')).encode())
    hist=Counter(r[2] for r in compact)
    result=dict(settings=vars(args),sources_sha256=hashes,native_sha256=sha256((HERE/'Union.cs').read_bytes()).hexdigest(),
        parents=refs,archived_placements=sum(archive),generated_placements=len(masks)-sum(archive),
        eligible_pairs_by_union_size_and_number_of_archived_parents=pair_counts,
        groups_truncated_by_sampling_cap=overflow,distinct_chosen_domains=len(unions),searched_nodes=sum(r[3] for r in compact),
        excluded=hist[-1],node_or_time_limit=hist[0],witnesses=hist[1],unvisited_after_initial_screen=hist[3],
        decision_fields=['first_parent','second_parent','status','nodes','slack_after_root_packing'],
        decision_status={'-1':'excluded','0':'node or time limit','1':'witness','3':'unvisited or pending when session ended'},
        decisions_sha256=sha256(decisions.read_bytes()).hexdigest())
    prefix.with_suffix('.json').write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='utf8')
    print('Statuses',hist,'search nodes',result['searched_nodes'],flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--orientation',choices=['literal','normal'],default='literal')
    ap.add_argument('--low',type=int,default=193);ap.add_argument('--high',type=int,default=205)
    ap.add_argument('--target',type=int,default=192);ap.add_argument('--nodes',type=int,default=12000)
    ap.add_argument('--cap',type=int,default=1500,help='maximum distinct domains per size and pair category, zero for all')
    ap.add_argument('--seconds',type=float,default=45);ap.add_argument('--seed',type=int,default=299)
    ap.add_argument('--output',default='unions-193-205');main(ap.parse_args())
