"""Search every simultaneous square-corner choice with two freely regrown ends."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
sys.path.insert(0,str(M/'305-rebuilding-the-middle'/'construct'))
from assemble import CSC,bank,read,shape,verify


def search(args):
    if args.group=='q8':
        rows=read(M/'248-rooted-arm-capacity'/'parents.json')['rows']
        donors={str(r['donor_index']):r['path'] for r in rows if r['edges']==96}
        n,target=8,98
    elif args.group.startswith('facet'):
        from seedpaths import facet_bank
        n,target,donors=9,192,facet_bank(args.group)
    else:
        n,target,donors,_=bank('all')
        if args.group=='records':donors={k:v for k,v in donors.items() if k.startswith('191:')}
        if args.group=='short':donors={k:v for k,v in donors.items() if k.startswith('190:')}
    if args.target is not None:target=args.target
    assert 0<=args.trim<min(map(len,donors.values()))-3
    assert target>max(map(len,donors.values()))-1-args.trim
    labels=list(donors);start=args.start;stop=min(len(labels),args.stop or len(labels));assert 0<=start<stop
    data=''.join(','.join(map(str,q))+'\n' for q in donors.values()).encode('ascii')
    source=HERE/'Corner.cs'
    with TemporaryDirectory() as temp:
        w=Path(temp);exe=w/'corner.exe';(w/'bank').write_bytes(data)
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',source],check=True)
        subprocess.run(list(map(str,[exe,w/'bank',n,target,args.trim,args.cap,start,stop,w/'out'])),check=True)
        lines=(w/'out').read_text().splitlines()
    known=None
    if n==9 and target in (189,190,191):
        if target==189:
            from seedpaths import facet_bank
            catalog=facet_bank('facet189')
        else:catalog=bank('all')[2]
        known={shape(q):label for label,q in catalog.items() if len(q)==target+1}
    witnesses=[];rows=[]
    for line in lines:
        s=line.split()
        if s[0]=='END':
            cores,capped,hits=map(int,s[1:]);continue
        if s[0]=='ROW':
            i,visits,limit,count=map(int,s[1:]);rows.append([labels[i],visits,limit,count]);continue
        assert s[0]=='PATH'
        i,offset,length,left,right=map(int,s[1:6]);donor=donors[labels[i]]
        flips=[] if s[6]=='-' else list(map(int,s[6].split(',')))
        assert all(0<k<length for k in flips) and all(b>a+1 for a,b in zip(flips,flips[1:]))
        core=donor[offset:offset+length+1]
        altered=list(core)
        for k in flips:altered[k]=core[k-1]^core[k]^core[k+1]
        q=list(map(int,s[7].split(',')));verify(q,n)
        assert len(q)==target+1 and q[left:left+length+1]==altered and left+right+length==target
        row=dict(donor=labels[i],offset=offset,core_edges=length,free_ends=[left,right],square_corners=flips,vertices=q)
        if n==8:
            ref=read(M/'276-partners-of-optimal-arms'/'input-arms.json')['published']['Carlson']['geometric_vertices']
            row['isometric_to_carlson']=shape(q)==shape(ref)
        if known is not None:row['catalogue_source']=known.get(shape(q))
        witnesses.append(row)
        if n==9 and target>=192:(HERE.parent/'longer-snake.json').write_text(json.dumps(row)+'\n')
    assert len(witnesses)==hits and sum(r[2] for r in rows)==capped
    complete=cores==(1+args.trim)*(stop-start) and capped==0
    result=dict(group=args.group,dimension=n,target=target,trim=args.trim,first=start,stop=stop,
                complete=complete,cores=cores,capped=capped,cap_per_core=args.cap,
                visits=sum(r[1] for r in rows),positive_cores=hits,donor_sha256=sha256(data).hexdigest(),
                kernel_sha256=sha256(source.read_bytes()).hexdigest(),rows=rows,witnesses=witnesses)
    f=HERE/f'{args.group}-{target}-trim{args.trim}-{start}-{stop}-cap{args.cap}.json'
    f.write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='utf8')
    print(f.name,cores,capped,hits,'visits',result['visits'],flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('group',choices=['q8','records','short','all','facet188','facet189','facet188-outside','facet189-outside'])
    p.add_argument('trim',type=int);p.add_argument('--target',type=int);p.add_argument('--cap',type=int,default=0)
    p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int);search(p.parse_args())
