"""Translate an interval and remove one obstructing internal site in an outer arm."""
from pathlib import Path
import sys, json, gzip, subprocess, tempfile
from collections import Counter
HERE=Path(__file__).resolve().parent
OLD=HERE.parents[1]/'313-three-coordinate-intervals/ports'
sys.path.insert(0,str(OLD))
from ports import CSC,checked,small,source

def main(bank,start,stop,mode):
    if bank=='five':
        n=5;paths=small(5,7)+small(5,8);target=14
    elif bank in ('even','odd','eight'):
        suffix={'eight':'eight98-1-gain30','even':'near190-1042-gain14','odd':'records-131-gain20'}[bank]
        data=json.loads(gzip.decompress((OLD/('reverse-'+suffix+'-arms1.json.gz')).read_bytes()))
        paths=[r['donor'] for r in data['examples']];n=data['dimension'];target=192 if n==9 else 99
    else:
        n,_,paths=source(bank,0,100000);target=192
    return search(bank,start,mode,n,paths[start:stop],target,HERE)

def search(bank,start,mode,n,paths,target,destination):
    stats=[];best=[]
    with tempfile.TemporaryDirectory() as raw:
        tmp=Path(raw);exe=tmp/'three.exe';inp=tmp/'input';out=tmp/'output'
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',HERE/'Three.cs'],check=True)
        inp.write_text('\n'.join(','.join(map(str,p)) for p in paths))
        subprocess.run(list(map(str,[exe,inp,out,n,target,100000,mode])),check=True)
        for line in out.read_text().splitlines():
            kind,*row=line.split()
            if kind=='S':stats.append(list(map(int,row)));continue
            i,l,h,mask,d=map(int,row[:5]);lens=list(map(int,row[5].split(',')));q=list(map(int,row[6].split(',')))
            p=paths[i];checked(q,n);assert len(q)==len(p)-2+sum(lens)
            best.append(dict(index=i+start,lo=l,hi=h,shift=mask,released=d,connections=lens,vertices=q,edges=len(q)-1,donor=p))
            if n==9 and len(q)>192:(destination.parent/'longer-snake.json').write_text(json.dumps(best[-1]))
    sums=[sum(r[k] for r in stats) for k in range(1,len(stats[0]))]
    result=dict(bank=bank,mode=mode,start=start,stop=start+len(stats),donor_lengths=dict(Counter(len(p)-1 for p in paths[:len(stats)])),columns=['source','endpoint_candidates','compatible_after_removal','separately_reachable','dfs_states','solutions','capped','clean_without_release','eligible_after_boundary_filter'],totals=sums,rows=stats,improvements=best)
    name=f'{bank}-{start}-{start+len(stats)}-{mode}'
    (destination/(name+'.json')).write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(name,sums,'maximum',max((w['edges'] for w in best),default=None))
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])
