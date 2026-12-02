"""Attach the full required face to long intervals of archived records in all cube frames."""
import argparse,json,subprocess
from tempfile import TemporaryDirectory
from search309 import HERE,M,OLD,CSC,masks,verify,word
from pathlib import Path
from hashlib import sha256

def directed(q):
    d={};return bytes(d.setdefault(a^b,len(d)) for a,b in zip(q,q[1:]))
def main(a):
    donors=[r['vertex_sequence'] for r in json.loads((M.parent/'work/bank9.json').read_bytes())]
    if a.control:
        donors=[json.loads((OLD/'snake-165.json').read_bytes())['vertices']]
    cores=[r['vertices'] for r in json.loads((OLD/'layered-cores.json').read_bytes())['cores']]
    seeds={}
    for q in cores:
        for s in (q,q[::-1]):seeds.setdefault(directed(s),s)
    arms=list(seeds.values());result=[];seen=set()
    src=HERE/'Dock.cs';orbit=masks()
    with TemporaryDirectory() as raw:
        p=Path(raw);ex=p/'dock.exe';bank=p/'records';seed=p/'anchors';out=p/'output'
        for f,qs in [(bank,donors),(seed,arms)]:f.write_text('\n'.join(','.join(map(str,q)) for q in qs),encoding='ascii')
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{ex}',src],check=True)
        subprocess.run(list(map(str,[ex,bank,seed,out,a.length,a.bridge,a.start,a.stop,a.cap])),check=True)
        for line in out.read_text().splitlines():
            if line.startswith('TOTAL'):total=list(map(int,line.split()[1:]));continue
            i,reverse,s,last,first,bridge,seq=line.split();q=list(map(int,seq.split(',')));i,reverse,s,last,first,bridge=map(int,(i,reverse,s,last,first,bridge))
            assert q[-len(arms[s]):]==arms[s] and last-first+bridge+len(arms[s])==len(q)
            donor=donors[i][::-1] if reverse else donors[i]
            assert directed(q[:last-first+1])==directed(donor[first:last+1])
            verify(q,9,False);mask=sum(1<<v for v in q if v<32);assert mask in orbit
            k=word(q)
            if k not in seen:
                seen.add(k);result.append(dict(edges=len(q)-1,vertices=q,source=i,reverse=reverse,range=[first,last],connector=bridge,seed=s))
    name=f'dock-{a.length}-b{a.bridge}-{a.start}-{min(len(donors),a.stop)}-c{a.cap}'
    if a.control:name+='-control'
    (HERE/(name+'.json')).write_text(json.dumps(dict(length=a.length,max_connector=a.bridge,cap=a.cap,range=[a.start,a.stop],
       directed_anchors=len(arms),source_sha256=sha256(src.read_bytes()).hexdigest(),chart_capped_placements_best=total,entries=result),separators=(',',':'))+'\n')
    if total[-1]>=192:(HERE.parent/'longer-snake.json').write_text(json.dumps(max(result,key=lambda r:r['edges']))+'\n')
    print(name,total,len(result),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('length',type=int);p.add_argument('bridge',type=int);p.add_argument('--start',type=int,default=0)
    p.add_argument('--stop',type=int,default=131);p.add_argument('--cap',type=int,default=100000)
    p.add_argument('--control',action='store_true');main(p.parse_args())
