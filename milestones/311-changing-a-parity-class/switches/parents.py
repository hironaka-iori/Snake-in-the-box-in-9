"""Independently choose positions from two different one-chord extensions at length 192."""
from directed import HERE,CSC,verify,word
from tempfile import TemporaryDirectory
from pathlib import Path
from hashlib import sha256
import json,argparse,subprocess

def source_bank(all_extensions=False,max_chords=9):
    records=json.loads((HERE.parents[2]/'work/bank9.json').read_bytes())
    seen=set();rows=[]
    for i,r in enumerate(records):
        seq=r['vertex_sequence']
        for q in (seq,seq[::-1]):
            for b in range(9):
                z=q[-1]^(1<<b)
                if z in q:continue
                counts=sum((z^v).bit_count()==1 for v in q[:-1])
                if not counts or counts>max_chords or (not all_extensions and counts!=1):continue
                s=q+[z];key=word(s)
                if key not in seen:seen.add(key);rows.append((i,s))
    return rows

def main(a):
    rows=source_bank(a.all_extensions,a.max_chords)
    if a.coil:
        c=json.loads((HERE.parents[1]/'243-coil-opening/coil9.json').read_bytes())['q9_rows'][0]['vertices']
        seen=set();coils=[]
        for k in range(len(c)):
            w=c[k:]+c[:k+1];key=word(w)
            if key not in seen:seen.add(key);coils.append((-1,w))
        rows=coils+rows
    if a.control:
        rows=[(0,[0,2,3,7,6]),(1,[0,1,3,2,6])]
    with TemporaryDirectory() as raw:
        p=Path(raw);f=p/'walks';out=p/'out';ex=p/'parents.exe';src=HERE/'Parents.cs'
        f.write_text('\n'.join(str(i)+' '+','.join(map(str,q)) for i,q in rows))
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{ex}',src],check=True)
        subprocess.run(list(map(str,[ex,f,out,a.mode,a.start,a.stop,a.top,'coil' if a.coil else 'path'])),check=True)
        entries=[]
        for l in out.read_text().splitlines():
            if l.startswith('TOTAL '):stats=list(map(int,l.split()[1:]));continue
            i,j,rev,p,h,q=l.split();i,j,rev,h=map(int,(i,j,rev,h));perm=list(map(int,p.split(',')));q=list(map(int,q.split(',')))
            verify(q,9,False);assert len(q)==len(rows[i][1])
            A=[v^rows[i][1][0] for v in rows[i][1]]
            B=rows[j][1][::-1] if rev else rows[j][1]
            B=[h^sum((((v^B[0])>>k)&1)<<perm[k] for k in range(9)) for v in B]
            assert all(x==y or x==z for x,y,z in zip(q,A,B)) and (rows[i][0]<0 or rows[i][0]!=rows[j][0])
            entries.append(dict(edges=len(q)-1,vertices=q,walks=[i,j],source_donors=[rows[i][0],rows[j][0]],reversed_right=rev,permutation=perm,translation=h))
        res=dict(source_sha256=sha256(src.read_bytes()).hexdigest(),bank_sha256=sha256(f.read_bytes()).hexdigest(),control=a.control,mode=a.mode,
                  source_count=len(rows),all_extensions=a.all_extensions,max_chords=a.max_chords,coil=a.coil,first_rows=[a.start,a.stop],top=a.top,totals=stats,entries=entries)
        title=f'parents-{a.mode}-{a.start}-{a.stop}'+(f'-{a.top}' if a.mode in ('top','shared') else '')+(f'-ends{a.max_chords}' if a.all_extensions else '')+('-coil' if a.coil else '')+('-control' if a.control else '')
        (HERE/(title+'.json')).write_text(json.dumps(res,separators=(',',':'))+'\n')
        if entries and not a.control:(HERE.parent/'longer-snake.json').write_text(json.dumps(entries[0])+'\n')
        print(title,stats,len(entries))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('mode',choices=('raw','pivot','top','shared'));p.add_argument('start',type=int);p.add_argument('stop',type=int)
    p.add_argument('--top',type=int,default=2);p.add_argument('--all-extensions',action='store_true');p.add_argument('--max-chords',type=int,default=9);p.add_argument('--coil',action='store_true');p.add_argument('--control',action='store_true');main(p.parse_args())
