"""Drop from the closed 189-edge catalogue to 188, then join its new transverse facets."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import csv
import io
import json
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
ROUND=HERE.parent.parent
sys.path.insert(0,str(ROUND))
from iterate import validate_placement
from extensions import parent_paths,shape
from recombine import CSC,PREV,read,save,sections,valid


def closure():
    root=ROUND.parents[1]
    with ZipFile(root/'work/record_snakes.csv.zip') as z:
        rows=csv.DictReader(io.StringIO(z.read('snakes_dim9_190.csv').decode()))
        parents=[list(map(int,r['vertices'].split())) for r in rows]
    parents.extend(r['vertex_sequence'] for r in read(root/'work/bank9.json'))
    parents.extend(q for name,i,q in parent_paths().values())
    parents.extend(r['path'] for r in read(ROUND/'g2-joins-189-0-12918-100000.json')['paths'])
    sites=[bytes(r['points']) for r in read(PREV/'extended.json')+read(ROUND/'generation2.json')]
    last=None
    for f in sorted((ROUND/'generations').glob('level-*.json'),key=lambda p:int(p.stem.split('-')[1])):
        last=read(f)
        assert last['complete'] and last['inputs']==len(sites)
        assert last['catalogue_sha256']==stamp(sites)
        parents.extend(r['path'] for r in last['paths'])
        sites.extend(bytes(r['points']) for r in last['facets'])
    assert last and last['extra_facets']==0 and len(set(sites))==len(sites)
    return sites,parents


def stamp(sites):
    return sha256(b''.join(len(s).to_bytes(2,'big')+s for s in sites)).hexdigest()


def strings(words):
    return [''.join(map(str,w)) for w in words]


def explore(sites,known,threshold,first,limit,start,stop,work,exe):
    src=work/'sites';old=work/'seen'
    with src.open('w',encoding='ascii') as f:
        for i,p in enumerate(sites):print(i,*p,file=f)
    old.write_text('\n'.join(sorted(strings(known))),encoding='ascii')
    args=[exe,src,8,threshold,192,-1,'census',first,limit,old,start,stop]
    paths=[];part=[];complete=False
    with subprocess.Popen(list(map(str,args)),stdout=subprocess.PIPE,text=True) as proc:
        for line in proc.stdout:
            t=line.split()
            if t[0]=='PART':part.append(list(map(int,t[1:])));continue
            if t[0] in ('DONE','STOP'):complete=t[0]=='DONE';continue
            assert t[0]=='PATH'
            a,b,code,delta=map(int,t[1:5]);q=list(map(int,t[5].split(',')))
            assert max(a,b)>=first and len(q)>threshold
            axes=validate_placement(q,sites,a,b,code,delta)
            key=shape(q)
            if key in known:continue
            known.add(key)
            row=dict(first=a,second=b,axes=axes,shift=delta,edges=len(q)-1,path=q)
            paths.append(row)
            if len(q)>=193:
                valid(q,9);save(HERE/'longer-snake.json',row)
        if proc.wait():raise RuntimeError('Facet join incomplete')
    return paths,complete,part


def growends(paths,old):
    hits={};expanded=set()
    for i,row in enumerate(paths):
        for reverse in (False,True):
            stack=[row['path'][::-1] if reverse else row['path']]
            while stack:
                q=stack.pop();key=tuple(q)
                if key in expanded:continue
                expanded.add(key)
                # Extending the right end, with reversal after each extension,
                # explores every allocation of up to four additions to both ends.
                used=set(q);end=q[-1]
                for axis in range(9):
                    w=end^(1<<axis)
                    if w in used or any((w^(1<<j)) in used and w^(1<<j)!=end for j in range(9)):continue
                    child=q+[w];word=shape(child)
                    if word not in old and word not in hits:
                        valid(child,9);hits[word]=dict(parent=i,edges=len(child)-1,path=child)
                        if len(child)>=193:save(HERE/'longer-snake.json',hits[word])
                    if len(child)<193:stack.extend((child,child[::-1]))
    return list(hits.values())


def main(args):
    sites,parents=closure();base_shapes={shape(q) for q in parents};n=len(sites)
    catalog_hash=stamp(sites)
    with TemporaryDirectory(prefix='snake299-descent188-') as tmp:
        work=Path(tmp);exe=work/'join.exe'
        subprocess.run([CSC,'/nologo','/optimize+','/out:'+str(exe),PREV/'forest_join.cs'],check=True)
        if args.mode=='harvest':
            previous=set(base_shapes)
            if not args.include_windows:
                for q in parents:
                    for j in range(len(q)-188):previous.add(shape(q[j:j+189]))
            for p in sorted(HERE.glob('parents-*.json')):
                earlier=read(p)
                if earlier['closed_catalogue_sha256']==catalog_hash:
                    previous.update(shape(r['path']) for r in earlier['paths'])
            stop=min(n,args.stop or n)
            suffix='-windows' if args.include_windows else ''
            out=HERE/f'parents-{args.start}-{stop}-{args.limit}{suffix}.json'
            if out.exists():raise ValueError('This sample has already been saved. Use a new start, stop or limit.')
            rows,complete,counts=explore(sites,previous,188,0,args.limit,args.start,stop,work,exe)
            if any(r['edges']>=192 for r in rows):return
            assert all(r['edges']==188 for r in rows)
            known=set(sites);extra=[]
            for i,r in enumerate(rows):
                for a,s,key in sections(r['path']):
                    if key not in known:
                        known.add(key);extra.append(dict(points=list(key),source=[i,a,s]))
            extensions=growends(rows,base_shapes)
            save(out,dict(closed_catalogue_sha256=catalog_hash,inputs=n,start=args.start,stop=stop,limit=args.limit,
                 complete=complete,counts=counts,paths=rows,facets=extra,unarchived_endpoint_extensions=extensions,
                 skipped_known_parent_windows=not args.include_windows,
                 excluded_from_harvest='Known closure paths, previous samples and, when indicated, consecutive 188-edge windows'))
            print('188-edge parents',len(rows),'new facets',len(extra),'new endpoint extensions',Counter(r['edges'] for r in extensions))
            return
        sources={};seen=set(sites)
        for p in sorted(HERE.glob('parents-*.json')):
            block=read(p);assert block['closed_catalogue_sha256']==catalog_hash
            sources[p.name]=sha256(p.read_bytes()).hexdigest()
            for r in block['facets']:
                shape8=bytes(r['points'])
                if shape8 not in seen:sites.append(shape8);seen.add(shape8)
        if len(sites)==n:raise ValueError('No new 188-derived facet is yet available')
        initial_size=len(sites)
        complete_189=HERE/f'return-189-0-{initial_size}-0.json'
        recut_file=HERE/f'recut-189-{initial_size}.json'
        if args.mode=='recut':
            census=read(complete_189)
            assert census['complete'] and census['first_new']==n and census['expanded_sha256']==stamp(sites)
            fresh=[];words=set(base_shapes);extra=[]
            for r in census['paths']:
                q=r['path'];word=shape(q)
                assert word not in words and q and r['edges']==len(q)-1
                valid(q,9);words.add(word)
                if len(q)!=190:continue
                i=len(fresh);fresh.append(r)
                for a,s,k in sections(q):
                    if k not in seen:
                        seen.add(k);extra.append(dict(points=list(k),source=[i,a,s]))
            ext=growends(fresh,words)
            save(recut_file,dict(catalogue_sha256=stamp(sites),source_file=complete_189.name,
                source_sha256=sha256(complete_189.read_bytes()).hexdigest(),parent_count=len(fresh),
                new_facets=extra,endpoint_extensions=ext,endpoint_counts=dict(Counter(r['edges'] for r in ext))))
            print('Outside 189 parents',len(fresh),'new transverse facets',len(extra),
                  'new endpoint extensions',Counter(r['edges'] for r in ext))
            return
        first=n;label='return'
        if args.mode=='ascend':
            recut=read(recut_file)
            assert recut['catalogue_sha256']==stamp(sites)
            assert recut['source_sha256']==sha256(complete_189.read_bytes()).hexdigest()
            first=len(sites);label='ascend'
            for r in recut['new_facets']:
                f=bytes(r['points']);assert f not in seen
                sites.append(f);seen.add(f)
            sources[recut_file.name]=sha256(recut_file.read_bytes()).hexdigest()
            base_shapes.update(shape(r['path']) for r in read(complete_189)['paths'])
        stop=min(len(sites),args.stop or len(sites));out=HERE/f'{label}-{args.target}-{args.start}-{stop}-{args.limit}.json'
        paths,complete,counts=explore(sites,base_shapes,args.target,first,args.limit,args.start,stop,work,exe)
        save(out,dict(target=args.target,closed_catalogue_sha256=catalog_hash,expanded_sha256=stamp(sites),
             first_new=first,inputs=len(sites),input_samples=sources,start=args.start,stop=stop,
             complete=complete,counts=counts,paths=paths,new_shapes_by_edges=dict(Counter(r['edges'] for r in paths))))
        print(label,args.target,'complete',complete,'path lengths',Counter(r['edges'] for r in paths))


if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('mode',choices=['harvest','return','recut','ascend']);a.add_argument('--target',type=int,choices=[189,190,191,192],default=192)
    a.add_argument('--include-windows',action='store_true')
    a.add_argument('--start',type=int,default=0);a.add_argument('--stop',type=int);a.add_argument('--limit',type=int,default=64)
    main(a.parse_args())
