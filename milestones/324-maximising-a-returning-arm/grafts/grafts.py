"""Join two native components to both fragments of a Q8 donor with one interval removed."""
from argparse import ArgumentParser
from collections import Counter
from itertools import groupby
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import subprocess
import sys

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
sys.path.insert(0,str(M/'322-shortening-the-retained-arm/audit'))
from chamber_cover import N,canon,runs
from native_return_families import pieces
sys.path.insert(0,str(M/'322-shortening-the-retained-arm/fold'))
from folded_lift import check_path
sys.path.insert(0,str(M/'313-three-coordinate-intervals/ports'))
from ports import CSC


def read(path):return json.loads(path.read_bytes())
def save(path,obj):path.write_text(json.dumps(obj,separators=(',',':'))+'\n',encoding='utf-8',newline='\n')
def textrow(p):return ','.join(map(str,p))


def paths_in(holes):
    def extend(p,sites):
        if len(p)>=3 and p[0]<p[-1]: yield p
        for x in (N[p[-1]]&holes)-sites:
            if len(N[x]&sites)==1:yield from extend(p+[x],sites|{x})
    for v in sorted(holes):
        yield from extend([v],{v})


def native_shapes():
    bank=read(M/'248-rooted-arm-capacity/parents.json')['rows']
    out={}
    for row in bank:
        d=row['donor_index']
        if d not in (30,49,59,69,73):continue
        donor=row['path']
        for off in range(len(donor)-91):
            label=f'{d}-{off}-91'
            for p in runs(tuple(donor[off:off+92])):
                used=set(p)
                holes={x for x in range(256) if x not in used and not N[x]&used}
                for r in paths_in(holes):
                    a,other=canon(p,set(r))
                    key=(tuple(a),tuple(other))
                    if key not in out:
                        ends=sorted(v for v in other if len(N[v]&set(other))==1)
                        s=[ends[0]]
                        for v in s:s.extend(sorted((N[v]&set(other))-set(s)))
                        assert set(s)==set(other) and s[-1]==ends[-1]
                        out[key]=dict(main=a,returned=s,windows=set())
                    out[key]['windows'].add(label)
    result=[out[k] for k in sorted(out)]
    for row in result:row['windows']=sorted(row['windows'])
    old=read(M/'323-return-at-91/native/geometry-91.json')
    for row in old['masks'].values():
        comps=pieces(set(row['other']))
        if len(comps)==1 and len(comps[0])>=3:
            a,s=canon(row['run'],set(row['other']))
            assert set(row['windows'])<=set(out[tuple(a),tuple(s)]['windows'])
    return result


def word(p):
    axes={}
    return tuple(axes.setdefault(x^y,len(axes)) for x,y in zip(p,p[1:]))


def far_donors(bank):
    source=[]
    carlson=read(M/'321-rejoining-a-severed-arm/carlson-192.json')['donor']
    source.append(('Carlson',carlson))
    if bank!='carlson':
        rows=read(M/'276-partners-of-optimal-arms/input-arms.json')['classification']
        source.extend(('round276-'+k,r['path']) for k,r in rows.items())
        compressed=M/'267-fixed-arm-extensions/donor-paths.json.gz'
        for i,(w,_) in enumerate(json.loads(gzip.decompress(compressed.read_bytes()))):
            walk=bytes.fromhex(w)
            if len(walk)<(96 if bank=='96plus' else 97): continue
            p=[0]
            for b in walk:p.append(p[-1]^(1<<b))
            source.append(('round267-'+str(i),p))
    unique={}
    for name,p in source:
        check_path(p,8)
        key=min(word(p),word(p[::-1]))
        if key not in unique:unique[key]=dict(name=name,path=p)
    return list(unique.values())


def verify(q,row,placed,expected):
    check_path(q,9)
    assert len(q)-1==expected
    parts=[list(g) for k,g in groupby(q,key=lambda x:x>>8)]
    assert len(parts)==4 and parts[0] in (row['main'],row['main'][::-1])
    assert parts[2] in (row['returned'],row['returned'][::-1])
    assert [x-256 for x in parts[1]+parts[3]]==placed


def run(bank,floor):
    native=native_shapes()
    far=far_donors(bank)
    with TemporaryDirectory() as raw:
        work=Path(raw)
        (work/'native').write_text('\n'.join(textrow(r['main'])+' '+textrow(r['returned']) for r in native))
        (work/'far').write_text('\n'.join(textrow(r['path']) for r in far))
        exe=work/'graft.exe'
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',HERE/'Holes.cs'],check=True)
        res=subprocess.run(list(map(str,[exe,work/'native',work/'far',floor,work/'summary',work/'witness'])),
                           capture_output=True,text=True,check=True)
        counts={}
        for line in (work/'summary').read_text().splitlines():
            length,selections,triples,maps,accepted=map(int,line.split())
            counts[str(length)]=dict(assignments=selections,distance_matches=triples,relative_isometries=maps,
                                     accepted=accepted)
        witnesses=[]
        for line in (work/'witness').read_text().splitlines():
            cols=line.split()
            length,n,f,i,h,translation,a,b,c,d=map(int,cols[:10])
            perm=list(map(int,cols[10].split(',')))
            q=list(map(int,cols[11].split(',')))
            p=far[f]['path']
            def transform(x):return translation^sum(1<<b for k,b in enumerate(perm) if x&(1<<k))
            def fragment(first,last):return [p[j] for j in range(first,last+(1 if last>=first else -1),1 if last>=first else -1)]
            occ=[transform(x) for x in fragment(a,b)+fragment(c,d)]
            verify(q,native[n],occ,length)
            witnesses.append(dict(edges=length,native=n,donor=f,gap_start=i,gap_sites=h,translation=translation,
                                  middle_indices=[a,b],terminal_indices=[c,d],both_fragments_complete=len(occ)==len(p)-h,
                                  axis_permutation=perm,vertices=q,candidate_pairs=len(q)*(len(q)-1)//2))
    dest=HERE/f'{bank}-{floor}.json'
    save(dest,dict(bank=bank,floor=floor,native=native,opposite=far,counts=counts,witnesses=witnesses))
    print(dest.name,'native masks',len(native),'opposite',dict(Counter(len(r['path'])-1 for r in far)),
          'isometries',sum(r['relative_isometries'] for r in counts.values()),
          'accepted',sum(r['accepted'] for r in counts.values()),'witnesses',[w['edges'] for w in witnesses],
          'native output',res.stdout.strip(),flush=True)


if __name__=='__main__':
    ap=ArgumentParser();ap.add_argument('bank',choices=['carlson','97plus','96plus']);ap.add_argument('floor',type=int)
    args=ap.parse_args();run(args.bank,args.floor)
