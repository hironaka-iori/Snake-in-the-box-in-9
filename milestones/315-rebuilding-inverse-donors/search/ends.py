"""Enumerate both freely extended endpoints of every three-connector construction."""
from forward import HERE,ROUND314,new_donors
from three import CSC,checked
from pathlib import Path
import json,tempfile,subprocess,sys

def main(bank,start,stop,mode):
    n=8 if bank=='new-eight' else 9
    paths=new_donors(bank,start,stop)
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp);inp=t/'in';out=t/'out';src=t/'Three.cs';exe=t/'ends.exe'
        text=(ROUND314/'search/Three.cs').read_text('ascii').replace('class Three {','partial class Three {',1)
        text=text.replace('if(edges<=best)return;best=edges;var p=', 'var p=')
        text=text.replace('output.WriteLine("W "', 'BothEnds(p);if(edges<=best)return;best=edges;output.WriteLine("W "')
        text=text.replace('Search(mode);','endpointStates=endpointWays=0;Search(mode);')
        text=text.replace('+" "+possibleAfter);','+" "+possibleAfter+" "+endpointStates+" "+endpointWays);')
        src.write_text(text,encoding='ascii')
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',src,HERE/'Ends.cs'],check=True)
        inp.write_text('\n'.join(','.join(map(str,q)) for q in paths))
        subprocess.run(list(map(str,[exe,inp,out,n,99 if n==8 else 192,100000,mode])),check=True)
        results=[];rows=[]
        with out.open() as file:
            for line in file:
                tag,*r=line.split()
                if tag=='S':rows.append(list(map(int,r)));continue
                if tag!='X':continue
                i,a,b=map(int,r[:-1]);q=list(map(int,r[-1].split(',')));checked(q,n)
                results.append(dict(donor=start+i,extensions=[a,b],edges=len(q)-1,path=q))
                if n==9 and len(q)>192:(HERE.parent/'longer-snake.json').write_text(json.dumps(results[-1]))
    totals=[sum(r[i] for r in rows) for i in range(1,len(rows[0]))]
    data=dict(bank=bank,start=start,stop=start+len(rows),mode=mode,totals=totals,rows=rows,improvements=results,
              columns=['source','endpoint_candidates','compatible_after_removal','separately_reachable','dfs_states','core_constructions','capped','clean_without_release','eligible_after_boundary_filter','end_states','extended_constructions'])
    (HERE/f'ends-{bank}-{start}-{start+len(rows)}-{mode}.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
    print(bank,start,stop,mode,totals,'maximum',max((w['edges'] for w in results),default=None),flush=True)
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])
