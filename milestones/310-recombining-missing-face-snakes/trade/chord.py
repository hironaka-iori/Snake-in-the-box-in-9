"""Repair the single chord introduced while reinstating the missing site in a 189-edge walk."""
from switch import HERE,PREV,GROW,CSC,masks,word,verify
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
from hashlib import sha256
import json,argparse,subprocess
def main(a):
    source=HERE.parent/'parity/all-marked-omit-1-0-16.json'
    q=json.loads(source.read_bytes())['witness']['vertices'][:];assert q[62]==41 and q[71]==77
    q[62]=32;q[71]=9
    assert len(set(q))==190 and all((x^y).bit_count()==1 for x,y in zip(q,q[1:]))
    bad=[(i,j) for i,j in combinations(range(len(q)),2) if j>i+1 and (q[i]^q[j]).bit_count()==1]
    assert bad==[(62,65)];mask=sum(1<<v for v in q if v<32);assert mask in masks()
    (HERE/'one-chord-189.json').write_text(json.dumps(dict(vertices=q,edges=189,changed_indices=[62,71],changed_values=[32,9],
       original=json.loads(source.read_bytes())['witness']['source'],face_mask=mask,chord_indices=bad[0],
       chord_vertices=[q[i] for i in bad[0]],closest_induced=q[:63]+q[65:]),separators=(',',':'))+'\n')
    verify(q[:63]+q[65:],9,False)
    with TemporaryDirectory() as raw:
        p=Path(raw);ex=p/'fix.exe';bank=p/'walk';out=p/'result';orig=p/'Trade.cs';src=HERE/'RepairChord.cs'
        orig.write_text((GROW/'Trade.cs').read_text().replace('public static void Main','static void OldEntry'),encoding='ascii')
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{ex}',orig,src],check=True);bank.write_text(','.join(map(str,q)),encoding='ascii')
        subprocess.run(list(map(str,[ex,bank,out,62,65,a.span,a.extra,a.target,a.report,a.cap])),check=True)
        rows=[];seen=set()
        for l in out.read_text().splitlines():
            tag,*v=l.split()
            if tag=='TOTAL':stats=list(map(int,v));continue
            t=int(v[0]);i=t//100000;j=(t%100000)//200;k=t%200-1
            x=list(map(int,v[1].split(',')));verify(x,9,False);key=word(x)
            assert {v for v in x if v<32}=={v for v in q if v<32}
            remove=set(q[i:j+1]);remove.update([q[k]] if k>=0 else []);assert set(q)-remove<=set(x)
            if key in seen:continue
            seen.add(key);rows.append(dict(vertices=x,edges=len(x)-1,removed_interval=[i,j],extra_index=k))
        name=f'onechord-span{a.span}-extra{a.extra}-target{a.target}-report{a.report}-cap{a.cap}'
        (HERE/(name+'.json')).write_text(json.dumps(dict(source_sha256=[sha256(f.read_bytes()).hexdigest() for f in (orig,src,source)],
           max_interval=a.span,extra_drops=a.extra,target=a.target,reported=a.report,cap=a.cap,totals=stats,entries=rows),separators=(',',':'))+'\n')
        if stats[-1]>=192:(HERE.parent/'longer-snake.json').write_text(json.dumps(max(rows,key=lambda r:r['edges']))+'\n')
        print(name,stats,len(rows))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('span',type=int);p.add_argument('--extra',type=int,default=0);p.add_argument('--target',type=int,default=192)
    p.add_argument('--report',type=int,default=188);p.add_argument('--cap',type=int,default=80000);main(p.parse_args())
