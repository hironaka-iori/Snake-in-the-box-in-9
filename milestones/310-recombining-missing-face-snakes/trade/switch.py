"""Change the four-run face template, repair forced exterior conflicts, and reconnect."""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
PREV=HERE.parent.parent/"309-rebuilding-the-missing-face"
GROW=PREV/"grow"
sys.path.insert(0,str(GROW))
from search309 import CSC,word,masks,verify
from pathlib import Path
from tempfile import TemporaryDirectory
import json,argparse,subprocess
from hashlib import sha256
def main(a):
    donors={}
    for f in [PREV/'transplant/high-seeds.json',*sorted(GROW.glob('trade-*.json')),*sorted(HERE.glob('switch-*.json'))]:
        if not f.exists():continue
        x=json.loads(f.read_bytes())
        for r in x.get('seeds',x.get('entries',[])):
            if r['edges']>=a.floor:donors[word(r['vertices'])]=r['vertices']
    bank=sorted(donors.values(),key=lambda q:-len(q))[a.start:a.start+a.count];assert bank
    orb=masks()
    with TemporaryDirectory() as raw:
        p=Path(raw);exe=p/'frames.exe';inp=p/'bank';maskf=p/'masks';out=p/'result';core=p/'Trade.cs'
        inp.write_text('\n'.join(','.join(map(str,q)) for q in bank),encoding='ascii')
        maskf.write_text('\n'.join(map(str,sorted(orb))),encoding='ascii')
        core.write_text((GROW/'Trade.cs').read_text().replace('public static void Main','static void TradeMain'),encoding='ascii')
        src=HERE/'FaceChange.cs';subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',core,src],check=True)
        subprocess.run(list(map(str,[exe,inp,out,maskf,a.overlap,a.delete,a.gain,a.report,a.cap,a.leaves,a.optional])),check=True)
        rows=[];seen=set();hist={}
        for ln in out.read_text().splitlines():
            tag,*v=ln.split()
            if tag=='TOTAL':stats=list(map(int,v));continue
            if tag=='PROFILE':hist[v[0]]=int(v[1]);continue
            i=int(v[0]);q=list(map(int,v[1].split(',')));k=word(q)
            if k in seen:continue
            seen.add(k);verify(q,9,False);mask=sum(1<<z for z in q if z<32);old=sum(1<<z for z in bank[i] if z<32)
            assert mask in orb and mask!=old and (mask&old).bit_count()>=a.overlap
            removed=set(bank[i])-set(q);assert sum(z>=32 for z in removed)<=a.delete
            rows.append(dict(vertices=q,edges=len(q)-1,source=i,old_mask=old,mask=mask,removed=sorted(removed)))
        name=f'switch-{a.overlap}-d{a.delete}-g{a.gain}-r{a.report}-{a.start}-{len(bank)}-cap{a.cap}-leaf{a.leaves}'
        if a.optional:name+=f'-extra{a.optional}'
        outdata=dict(original_word_keys=[word(q).hex() for q in bank],source_sha256=[sha256(f.read_bytes()).hexdigest() for f in (core,src)],
          overlap=a.overlap,removed_outside_cap=a.delete,additional_edges_cap=a.gain,reported=a.report,native_totals=stats,forest_profiles=hist,entries=rows)
        (HERE/(name+'.json')).write_text(json.dumps(outdata,separators=(',',':'))+'\n')
        if stats[-1]>=192:(HERE.parent/'longer-snake.json').write_text(json.dumps(max(rows,key=lambda r:r['edges']))+'\n')
        print(name,stats,len(rows),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('overlap',type=int);p.add_argument('delete',type=int)
    p.add_argument('--gain',type=int,default=8);p.add_argument('--floor',type=int,default=187);p.add_argument('--report',type=int,default=185)
    p.add_argument('--start',type=int,default=0);p.add_argument('--count',type=int,default=14);p.add_argument('--cap',type=int,default=25000)
    p.add_argument('--leaves',type=int,default=40);p.add_argument('--optional',type=int,default=0);main(p.parse_args())
