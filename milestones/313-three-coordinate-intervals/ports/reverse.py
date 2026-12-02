"""Extract induced donor paths whose translated interval reconstructs a known long snake."""
from ports import HERE,CSC,checked,key,source
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import json,subprocess,argparse,gzip

def main(a):
    m=HERE.parents[1]
    if a.bank=='eight98':
        n=8;seq=[r['path'] for r in json.loads((m/'248-rooted-arm-capacity/parents.json').read_bytes())['rows'] if r['edges']==98]
    else:n,_,seq=source(a.bank,0,a.take)
    with TemporaryDirectory() as raw:
        p=Path(raw);f=p/'bank';o=p/'result';ex=p/'reverse.exe';src=HERE/'Unjoin.cs'
        f.write_text('\n'.join(','.join(map(str,q)) for q in seq));subprocess.run([CSC,'/nologo','/optimize+',f'/out:{ex}',src],check=True)
        stats=list(map(int,subprocess.check_output(list(map(str,[ex,f,o,n,a.gain,a.arm])),text=True).split()))
        examples={};hist={};patterns=[]
        for l in o.read_text().splitlines():
            i,mask,s,t,u,v=map(int,l.split());q=seq[i];d=q[:s]+[x^mask for x in q[t:u+1]]+q[v+1:];checked(d,n)
            assert d[s]==q[s] and d[s+u-t]==q[v] and s>=a.arm and len(q)-1-v>=a.arm
            k=key(d);w=mask.bit_count();moved=q[s:t+1]+q[t+1:u+1]+q[u+1:v+1];assert moved==q[s:v+1]
            histogram=(len(d)-1,w,sum(j>w for j in [t-s,v-u]));hist[str(histogram)]=hist.get(str(histogram),0)+1
            if k not in examples:examples[k]=dict(donor=d,record=i,translation=mask,record_port_indices=[s,t,u,v],donor_interval=[s,s+u-t],port_lengths=[t-s,v-u])
            patterns.append([i,mask,s,t,u,v])
        title=f'reverse-{a.bank}-{len(seq)}-gain{a.gain}-arms{a.arm}'
        res=dict(bank=a.bank,dimension=n,maximum_gain=a.gain,minimum_outer_arm=a.arm,input_sha256=sha256(f.read_bytes()).hexdigest(),
                 native_sha256=sha256(src.read_bytes()).hexdigest(),pairs=stats[0],valid=stats[1],both_strict=stats[2],distinct_donors=len(examples),
                 spectrum=hist,examples=sorted(examples.values(),key=lambda r:-len(r['donor'])))
        assert stats[1]==len(patterns)
        (HERE/(title+'.json.gz')).write_bytes(gzip.compress(json.dumps(res,separators=(',',':')).encode(),mtime=0))
        print(title,stats,len(examples),max((len(r['donor'])-1 for r in examples.values()),default=None))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('bank');p.add_argument('--take',type=int,default=131);p.add_argument('--gain',type=int,default=20);p.add_argument('--arm',type=int,default=1);main(p.parse_args())
