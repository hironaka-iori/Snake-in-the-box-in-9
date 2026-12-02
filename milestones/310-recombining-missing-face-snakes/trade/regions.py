"""Exchange several disjoint regions of two face-aligned near-record paths."""
from itertools import permutations
from switch import HERE,PREV,GROW,CSC,masks,verify,word
from pathlib import Path
import json,subprocess,argparse
from tempfile import TemporaryDirectory
from hashlib import sha256

def frames(face):
    points=[v for v in range(32) if face>>v&1];all_lower=[];to_required={}
    for p in permutations(range(5)):
        image=[sum(((v>>j)&1)<<p[j] for j in range(5)) for v in range(32)]
        for shift in range(32):
            table=[w^shift for w in image];out=sum(1<<table[v] for v in points)
            if out==face:all_lower.append(table)
            if out not in to_required:to_required[out]=[table.index(v) for v in range(32)]
    full=[]
    for low in all_lower:
        for p in permutations(range(4)):
            high=[sum(((v>>j)&1)<<p[j] for j in range(4)) for v in range(16)]
            full.append([low[v&31]|(high[v>>5]<<5) for v in range(512)])
    assert len(full)==96 and len(to_required)==960
    return full,to_required

def main(a):
    first=PREV/'transplant/high-seeds.json';original=json.loads(first.read_bytes())['seeds']
    face=sum(1<<v for v in original[0]['vertices'] if v<32);transforms,normalize=frames(face)
    candidates=[r['vertices'] for r in original]
    if a.imports:
        for f in sorted((HERE.parent/'transplant').glob('import*.json')):
            for row in json.loads(f.read_bytes()).get('examples',[]):
                if row.get('whole_face') and row['edges']>=a.floor_source:candidates.append(row['vertices'])
    if a.broad:
        r=json.loads((PREV/'transplant/two-assembly.json').read_bytes())
        for obs in r['examples']:
            if not obs['whole_face'] or obs['edges']<a.floor_source:continue
            cfg=obs['source'];axes=sorted(range(9),key=lambda j:not cfg['axes']>>j&1)
            candidates.append([sum(((v^cfg['fixed'])>>j&1)<<k for k,j in enumerate(axes)) for v in obs['vertices']])
        for f in [*sorted(GROW.glob('trade-*.json')),*sorted(HERE.glob('switch-*.json')),*sorted(HERE.glob('regions-*.json'))]:
            candidates.extend(r['vertices'] for r in json.loads(f.read_bytes()).get('entries',[]) if r['edges']>=a.floor_source)
    bank={}
    for q in candidates:
        if len(q)-1<a.floor_source:continue
        mapping=normalize[sum(1<<v for v in q if v<32)]
        aligned=[(v&~31)|mapping[v&31] for v in q]
        bank.setdefault(word(aligned),aligned)
    bank=sorted(bank.values(),key=lambda q:-len(q))[:a.take];assert bank and a.start<len(bank)
    end=min(a.stop,len(bank))
    with TemporaryDirectory() as raw:
        p=Path(raw);inp=p/'bank';maps=p/'transforms';out=p/'result';ex=p/'regions.exe';src=HERE/('UnionPaths.cs' if a.union else 'Ports.cs' if a.ports else 'Regions.cs')
        for f,rows in ((inp,bank),(maps,transforms)):f.write_text('\n'.join(','.join(map(str,s)) for s in rows),encoding='ascii')
        compile_sources=[src]
        if a.free:
            text=src.read_text().replace('class Ports {','partial class Ports {').replace('Search(components,cc);','freeLimit='+str(a.free)+';FreeSearch(components,cc,-1);')
            updated=p/'base.cs';updated.write_text(text,encoding='ascii')
            compile_sources=[updated,HERE/'FreePorts.cs']
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{ex}',*compile_sources],check=True)
        subprocess.run(list(map(str,[ex,inp,maps,out,a.report,a.cap,a.limit,a.common,a.start,end])),check=True)
        rows=[];seen=set()
        for l in out.read_text().splitlines():
            tag,*v=l.split()
            if tag=='TOTAL':totals=list(map(int,v));continue
            i,j,k=map(int,v[:3]);left,add=map(int,v[3:5]) if tag=='FREE' else (0,0)
            q=list(map(int,v[5 if tag=='FREE' else 3].split(',')))
            K=word(q)
            if K in seen:continue
            seen.add(K);verify(q,9,False);assert sum(1<<v for v in q if v<32)==face
            A=set(bank[i]);B={transforms[k][x] for x in bank[j]};V=set(q[:left]+q[left+add:]);common=A&B
            assert common<=V<=A|B
            todo=A^B;sizes=[]
            if a.ports:
                for donor in (bank[i],[transforms[k][x] for x in bank[j]]):
                    run=[]
                    for x in [*donor,None]:
                        if x is None or x in common:
                            if run:assert not (V&set(run)) or set(run)<=V
                            run=[]
                        else:run.append(x)
            while todo:
                z=todo.pop();comp={z};stack=[z]
                while stack:
                    x=stack.pop()
                    for b in range(9):
                        y=x^(1<<b)
                        if y in todo:todo.remove(y);comp.add(y);stack.append(y)
                if not a.ports and not a.union:assert (V&comp)==(A&comp) or (V&comp)==(B&comp)
                sizes.append(len(comp))
            rows.append(dict(edges=len(q)-1,vertices=q,parents=[i,j],transform=k,common_vertices=len(common),region_sizes=sizes,free_bridge=[left,add]))
        name=f'{"union" if a.union else "ports" if a.ports else "regions"}-{a.floor_source}-{len(bank)}-{a.start}-{end}-r{a.report}-c{a.common}-cap{a.cap}'
        if a.free:name+=f'-free{a.free}'
        if a.imports:name+='-imports'
        (HERE/(name+'.json')).write_text(json.dumps(dict(hashes=[sha256(f.read_bytes()).hexdigest() for f in [*compile_sources,inp,maps]],
           donor_words=[word(q).hex() for q in bank],source_range=[a.start,end],minimum_common=a.common,required_edges=a.report,per_pair_cap=a.cap,
           totals=totals,entries=rows),separators=(',',':'))+'\n')
        if totals[-1]>=192:(HERE.parent/'longer-snake.json').write_text(json.dumps(max(rows,key=lambda r:r['edges']))+'\n')
        print(name,totals,len(rows),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--broad',action='store_true');p.add_argument('--floor-source',type=int,default=187)
    p.add_argument('--report',type=int,default=188);p.add_argument('--common',type=int,default=0);p.add_argument('--cap',type=int,default=30000)
    p.add_argument('--limit',type=int,default=180);p.add_argument('--take',type=int,default=1000);p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int,default=1000)
    p.add_argument('--union',action='store_true');p.add_argument('--imports',action='store_true');p.add_argument('--ports',action='store_true');p.add_argument('--free',type=int,default=0);a=p.parse_args()
    if a.free:a.ports=True
    main(a)
