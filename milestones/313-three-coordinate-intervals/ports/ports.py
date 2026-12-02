"""Search both port connections without prescribing their lengths or directions."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import argparse,json,sys,subprocess
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'312-lifting-a-donor-interval/lifts'))
from four_more import source
from lift import CSC,checked,key

def small(n,e):
    q=[0];bank={}
    def go(axes):
        if len(q)==e+1:bank.setdefault(key(q),q[:]);return
        for b in range(min(n,axes+1)):
            v=q[-1]^(1<<b)
            if any((v^x).bit_count()<=1 for x in q[:-1]):continue
            q.append(v);go(max(axes,b+1));q.pop()
    go(0)
    return list(bank.values())

def main(a):
    if a.bank=='small':n=a.dim;bank=small(n,a.edges);base=len(bank);donors=bank[a.first:a.stop]
    elif a.bank.startswith('reverse-'):
        import gzip
        data=json.loads(gzip.decompress((HERE/(a.bank+'.json.gz')).read_bytes()));n=data['dimension'];base=data['distinct_donors']
        donors=[r['donor'] for r in data['examples'][a.first:a.stop]]
    else:
        if a.bank.startswith('windows'):
            sys.path.insert(0,str(HERE.parent/'lifts'))
            from six import donors as getbank
        else:getbank=source
        n,base,bank=getbank(a.bank,a.first,a.stop)[:3]
        if a.edges:
            unique={}
            for q in bank:
                for t in range(len(q)-a.edges):v=q[t:t+a.edges+1];unique.setdefault(key(v),v)
            donors=list(unique.values())
        else:donors=bank
    assert donors and 2<=a.weight<=n
    with TemporaryDirectory() as raw:
        p=Path(raw);f=p/'bank';o=p/'results';ex=p/'connect.exe';s=HERE/'Connect.cs'
        f.write_text('\n'.join(','.join(map(str,q)) for q in donors));kernel=s
        if a.maximum_weight>a.weight or a.outer_min:
            kernel=p/'range.cs';text=s.read_text().replace('if(weight(delta)!=k)continue;',f'k=weight(delta);if(k<{a.weight}||k>{max(a.weight,a.maximum_weight)})continue;')
            if a.outer_min:
                text=text.replace('if(hi>=lo+2&&z<hi)chart();',f'if(hi>=lo+2&&z<hi&&lo>={a.outer_min}&&m-1-hi>={a.outer_min})chart();')
            kernel.write_text(text,encoding='ascii')
        files=[kernel]
        if a.holes:
            extra=(HERE/'Holes.cs').read_text().replace('static void calculate()',f'const int minK={a.weight},maxK={max(a.maximum_weight,a.weight)},outer={a.outer_min};\n    static void calculate()')
            two=p/'holes.cs';two.write_text(extra,encoding='ascii');one=p/'base.cs'
            one.write_text(kernel.read_text().replace('class Connect {','partial class Connect {').replace('static void calculate(){','static void EarlierCalculate(){'),encoding='ascii')
            files=[one,two]
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{ex}',*files],check=True)
        subprocess.run(list(map(str,[ex,f,o,n,a.weight,a.cap,192 if n==9 else 1000])),check=True)
        rows=[];counts=[];holes=[];best=[None,None,None]
        for l in o.read_text().splitlines():
            tag,*w=l.split()
            if tag=='H':holes.append(list(map(int,w)));continue
            if tag=='S':counts.append(list(map(int,w)));continue
            i,shift,lo,hi,left,right=map(int,w[:6]);q=list(map(int,w[6].split(',')));d=donors[i];checked(q,n);checked(d,n)
            k=shift.bit_count();assert len(q)-len(d)==left+right and a.weight<=k<=max(a.weight,a.maximum_weight) and q[:lo+1]==d[:lo+1]
            b=lo+left;assert q[b:b+hi-lo+1]==[x^shift for x in d[lo:hi+1]] and q[b+hi-lo+right:]==d[hi:]
            category=(left>k)+(right>k)
            x=dict(edges=len(q)-1,vertices=q,donor=d,source_index=i,interval=[lo,hi],translation=shift,ports=[left,right])
            rows.append(x);best[category]=x
        sums=[sum(r[i] for r in counts) for i in range(1,7)]
        payload=dict(source_sha256=sha256(b''.join(f.read_bytes() for f in files)).hexdigest(),bank_sha256=sha256(f.read_bytes()).hexdigest(),bank=a.bank,base=base,
            dimension=n,minimum_outer_arm=a.outer_min,weight=a.weight,maximum_weight=max(a.weight,a.maximum_weight),edges=a.edges,original_donor_range=[a.first,a.stop],distinct_input=len(donors),cap=a.cap,
            totals=dict(zip(('intervals','disjoint_induced_arms','individually_connected','states','solutions','capped'),sums)),
            census=counts,hole_census=holes,best=best)
        title=f'ports-{a.bank}-{n}-{a.edges}-{a.first}-{a.stop}-w{a.weight}'+(f'to{a.maximum_weight}' if a.maximum_weight>a.weight else '')+(f'-arms{a.outer_min}' if a.outer_min else '')+('-holes' if a.holes else '')+f'-cap{a.cap}.json'
        (HERE/title).write_text(json.dumps(payload,separators=(',',':'))+'\n')
        if any(r['edges']>=192 for r in rows):(HERE.parent/'longer-snake.json').write_text(json.dumps(max(rows,key=lambda v:v['edges']))+'\n')
        print(title,len(donors),sums,[r and r['edges'] for r in best])
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('bank');p.add_argument('--weight',type=int,default=2);p.add_argument('--holes',action='store_true');p.add_argument('--maximum-weight',type=int,default=0);p.add_argument('--dim',type=int,default=5)
    p.add_argument('--edges',type=int,default=0);p.add_argument('--outer-min',type=int,default=0);p.add_argument('--cap',type=int,default=100000);p.add_argument('--first',type=int,default=0);p.add_argument('--stop',type=int,default=100)
    main(p.parse_args())
