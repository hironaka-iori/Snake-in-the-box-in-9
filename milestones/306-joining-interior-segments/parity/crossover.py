"""Cross two complete labelled parents and regrow their common endpoints freely."""
import argparse
import gzip
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from hashlib import sha256
from seedpaths import facet_bank,shape,archive_windows,HERE,M
from corner import CSC,verify,bank


def normal(q,mode,reverse):
    if reverse:q=q[::-1]
    steps=[(a^b).bit_length()-1 for a,b in zip(q,q[1:])]
    if mode==1:positions=reversed(range(len(steps)))
    elif mode==2:positions=sorted(range(len(steps)),key=lambda i:(abs(2*i+1-len(steps)),i))
    else:positions=range(len(steps))
    order=list(dict.fromkeys([steps[i] for i in positions]+list(range(9))))
    delta=q[0]^q[-1]
    order=[a for a in order if delta>>a&1]+[a for a in order if not delta>>a&1]
    perm=[order.index(i) for i in range(9)];table=[0]*512
    for i in range(1,512):
        bit=i&-i;table[i]=table[i^bit]|1<<perm[bit.bit_length()-1]
    return [table[v^q[0]] for v in q]


def source(f):
    if f=='new189':
        rows=json.loads((HERE/'189-reconstructions.json').read_bytes())['outside_all']
        return {r['donor']:r['vertices'] for r in rows}
    if f in ('colour108','closure7'):
        fname='first-189.json' if f=='colour108' else 'outside-closure.json'
        rows=json.loads((HERE.parent/'colour'/fname).read_bytes())['outside_all']
        return {f'{fname}:{i}':r['vertices'] for i,r in enumerate(rows)}
    if f=='archive189':
        result={}
        for k,q in bank('all')[2].items():
            for i in range(len(q)-189):
                piece=q[i:i+190];result.setdefault(shape(piece),(f'{k}@{i}',piece))
        return dict(result.values())
    return facet_bank(f)


def run(a):
    groups=source(a.seed),source(a.partner)
    seeds=list(groups[0].items());partners=list(groups[1].items())
    stop=min(len(partners),a.stop or len(partners));assert 0<=a.start<stop
    partners=partners[a.start:stop]
    left=[(lab,normal(q,a.mode,False)) for lab,q in seeds]
    right=[(lab,rev,normal(q,a.mode,rev)) for lab,q in partners for rev in (False,True)]
    known={}
    if a.target in (190,191):known={shape(q):k for k,q in bank('all')[2].items() if len(q)==a.target+1}
    src=(HERE/'Corner.cs').read_text()
    for old,new in [
        ('class Corner {','partial class Corner {'),
        ('for(int i=1;i<edges;i++)alt[i]=q[i-1]^q[i]^q[i+1];',
         'if(second!=null)alt=(int[])second.Clone(); else for(int i=1;i<edges;i++)alt[i]=q[i-1]^q[i]^q[i+1];'),
        ('void OutputPath(int l,int r) {','void OutputPath(int l,int r) { PositivePair();')]:
        assert src.count(old)==1;src=src.replace(old,new)
    with TemporaryDirectory() as tmp:
        w=Path(tmp);exe=w/'cross.exe';base=w/'Corner.cs';base.write_text(src,encoding='ascii')
        for file,items in [(w/'a',left),(w/'b',right)]:
            file.write_text(''.join(','.join(map(str,r[-1]))+'\n' for r in items),encoding='ascii')
        subprocess.run([CSC,'/nologo','/optimize+','/main:CrossMain',f'/out:{exe}',base,HERE/'Cross.cs'],check=True)
        subprocess.run(list(map(str,[exe,w/'a',w/'b',a.target,a.cap,0,len(right),w/'out'])),check=True)
        lines=(w/'out').read_text().splitlines()
    witness={};first_partner=None
    for line in lines:
        s=line.split()
        if s[0]=='END':
            pairs,capped,hits,visits,duplicate,negative=map(int,s[1:]);continue
        if s[0]=='PAIR':
            aa,bb=map(int,s[1:]);continue
        assert s[0]=='PATH' and int(s[1])==aa and s[2]=='0'
        l,r=map(int,s[4:6]);changed=set() if s[6]=='-' else set(map(int,s[6].split(',')))
        q=list(map(int,s[7].split(',')));verify(q,9);assert len(q)==a.target+1
        lab,p=left[aa];other,rev,t=right[bb]
        assert len(p)==len(t) and all(q[l+i]==(t if i in changed else p)[i] for i in range(len(p)))
        assert l+r+len(p)==a.target+1
        w=dict(seed=lab,partner=other,reverse_partner=rev,normalisation=a.mode,
               free_ends=[l,r],changed=sorted(changed),vertices=q,catalogue_source=known.get(shape(q)))
        witness.setdefault(shape(q),w)
        if a.target>=192:(HERE.parent/'longer-snake.json').write_text(json.dumps(w)+'\n')
    result=dict(seed=a.seed,partner=a.partner,source_range=[a.start,stop],target=a.target,normalisation=a.mode,
                permutations='match endpoint-difference axes; order by first, last or central transition',
                cap=a.cap,eligible_pairs=pairs,identical_pairs=duplicate,negative_pairs=negative,capped=capped,
                positive_pairs=hits,visits=visits,distinct_paths=len(witness),distinct_outside_archive=sum(w['catalogue_source'] is None for w in witness.values()),
                witnesses=list(witness.values()),kernel_sha256=sha256(src.encode()).hexdigest(),
                driver_sha256=sha256((HERE/'Cross.cs').read_bytes()).hexdigest())
    f=HERE/f'cross-{a.seed}-{a.partner}-{a.target}-m{a.mode}-{a.start}-{stop}-cap{a.cap}.json'
    f.write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='utf8')
    print(f.name,pairs,capped,hits,visits,result['distinct_paths'],result['distinct_outside_archive'],flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('seed',choices=['new189','colour108','closure7','facet189-outside'])
    p.add_argument('partner',choices=['facet189','facet189-outside','archive189','colour108','closure7']);p.add_argument('target',type=int)
    p.add_argument('--mode',type=int,choices=[0,1,2],default=0);p.add_argument('--start',type=int,default=0)
    p.add_argument('--stop',type=int);p.add_argument('--cap',type=int,default=0);run(p.parse_args())
