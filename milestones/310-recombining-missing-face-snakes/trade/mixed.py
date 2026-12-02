"""Search unions of full-face donors and literal parity-rebuilt 189-edge paths."""
from regions import HERE,PREV,CSC,frames,verify,word
from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess,argparse
from hashlib import sha256
def main(a):
    payload=json.loads((PREV/'transplant/high-seeds.json').read_bytes());marked=[r['vertices'] for r in payload['seeds']]
    S=set(v for v in marked[0] if v<32);mask=sum(1<<v for v in S)
    maps,normalise=frames(mask);first={}
    for f in sorted((HERE.parent/'transplant').glob('import*.json')):
        for r in json.loads(f.read_bytes()).get('examples',[]):
            if r.get('whole_face') and r['edges']>=187:marked.append(r['vertices'])
    for q in marked:
        rename=normalise[sum(1<<v for v in q if v<32)];q0=[(v&~31)|rename[v&31] for v in q];first.setdefault(word(q0),q0)
    inputs=[]
    for f in sorted((HERE.parent/'parity').glob('*.json')):
        data=json.loads(f.read_bytes());candidate=data.get('witness')
        if isinstance(candidate,dict) and candidate.get('edges',0)>=189 and candidate.get('vertices'):
            q=candidate['vertices']
            if len(set(q)&S)>=a.face_overlap:inputs.append((f.name,q))
    by_shape={}
    for f,q in inputs:
        verify(q,9,False);by_shape.setdefault(tuple(q),(f,q))
    names,second=zip(*by_shape.values());first=list(first.values());assert first and second
    with TemporaryDirectory() as raw:
        p=Path(raw);bank=p/'bank';perm=p/'perms';more=p/'other';out=p/'out';ex=p/'mixed.exe';src=HERE/'UnionPaths.cs'
        for f,data in [(bank,first),(perm,maps),(more,second)]:f.write_text('\n'.join(','.join(map(str,s)) for s in data),encoding='ascii')
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{ex}',src],check=True)
        subprocess.run(list(map(str,[ex,bank,perm,out,a.target,a.cap,120,a.common,a.start,min(len(first),a.stop),more,0 if a.any else mask])),check=True)
        rows=[];seen=set()
        for l in out.read_text().splitlines():
            tag,*v=l.split()
            if tag=='TOTAL':totals=list(map(int,v));continue
            i,j,k=map(int,v[:3]);q=list(map(int,v[3].split(',')));K=word(q)
            if K in seen:continue
            seen.add(K);verify(q,9,False);A=set(first[i]);B={maps[k][x] for x in second[j]};V=set(q)
            assert A&B <= V <= A|B and (a.any or {x for x in V if x<32}==S)
            rows.append(dict(edges=len(q)-1,vertices=q,parents=[i,j],transform=k,common=len(A&B),retained_face=len(V&S)))
        name=f'mixed-{len(first)}-{len(second)}-{a.start}-{min(len(first),a.stop)}-r{a.target}-c{a.common}-cap{a.cap}'+('-unmarked' if a.any else '')
        result=dict(source_sha256=sha256(src.read_bytes()).hexdigest(),bank_sha256=[sha256(f.read_bytes()).hexdigest() for f in (bank,perm,more)],
                    first_classes=[word(q).hex() for q in first],second_sources=names,second_classes=[word(q).hex() for q in second],marked_face_required=not a.any,
                    target=a.target,minimum_common=a.common,per_pair_cap=a.cap,totals=totals,entries=rows)
        (HERE/(name+'.json')).write_text(json.dumps(result,separators=(',',':'))+'\n')
        if any(len(r['vertices'])>=193 for r in rows):(HERE.parent/'longer-snake.json').write_text(json.dumps(max(rows,key=lambda r:r['edges']))+'\n')
        print(name,totals,len(rows))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--target',type=int,default=188);p.add_argument('--common',type=int,default=120);p.add_argument('--cap',type=int,default=10000)
    p.add_argument('--face-overlap',type=int,default=15);p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int,default=99);p.add_argument('--any',action='store_true');main(p.parse_args())
