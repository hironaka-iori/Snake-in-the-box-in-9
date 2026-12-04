"""Rebuild every connector on the single stored inverse placement of each selected donor."""
from forward import HERE, ROUND314, records
from three import checked,CSC
from pathlib import Path
import json,sys,tempfile,subprocess

def main(bank,start,stop,cap):
    dimension=8 if bank=='new-eight' else 9
    target=99 if dimension==8 else 192
    sys.path.insert(0,str(ROUND314/'inverse'))
    from controls import catalogue
    _,targets,_=catalogue({'new-eight':'eight98','new-even':'near190','new-odd':'records'}[bank])
    with tempfile.TemporaryDirectory() as raw:
        folder=Path(raw);inp=folder/'input';exe=folder/'fixed.exe';out=folder/'output'
        with inp.open('w',encoding='ascii') as stream:
            count=0;references={}
            for i,row in enumerate(records(bank)):
                if i<start:continue
                if i>=stop:break
                d=row['donor'];lo,hi=row['interval'];gap=row['release'];mask=row['mask']
                s,t,u,v=row['target_ports'];z,w=row['target_gap'];q=targets[row['record']]
                references[i]=row['record']
                parts=[d,q[s:t+1],q[u:v+1],q[z:w+1]]
                stream.write(f'{i} {lo} {hi} {mask} {gap} '+' '.join(','.join(map(str,p)) for p in parts)+'\n');count+=1
        src=folder/'Three.cs'
        native=(ROUND314/'search/Three.cs').read_text().replace('class Three {','partial class Three {',1)
        native=native.replace('int side=(stage+2)%3','int side=sequence[stage]').replace('port[((side+1)%3)*2]','port[sequence[stage+1]*2]').replace('Visit(0,port[4],0)','Visit(0,port[sequence[0]*2],0)')
        native=native.replace('int v=u^(1<<b);if(blocked[v]', 'int v=u^(1<<NextAxis(side,u,count,b));if(blocked[v]')
        src.write_text(native,encoding='ascii')
        subprocess.run([CSC,'/nologo','/optimize+','/main:FixedRoot',f'/out:{exe}',src,HERE/'Fixed.cs'],check=True)
        subprocess.run(list(map(str,[exe,inp,out,dimension,target,cap])),check=True)
        best=-1;stats=[];example=None;confirmed=set()
        with out.open() as file:
            for line in file:
                kind,*row=line.split()
                if kind=='S':
                    stats.append(list(map(int,row)));continue
                path=list(map(int,row[-1].split(',')));i=int(row[0])
                if i not in confirmed:
                    assert path==targets[references[i]]
                    confirmed.add(i)
                if len(path)-1>best:
                    checked(path,dimension);best=len(path)-1;example=dict(donor_number=int(row[0]),path=path)
                    if best>=192 and dimension==9:(HERE.parent/'longer-snake.json').write_text(json.dumps(example))
    result=dict(input_bank=bank,source_start=start,source_stop=start+len(stats),completed_input=(len(stats)==count),cap=cap,reference_witnesses_reconstructed_exactly=len(confirmed),
                rows=stats,columns=['donor_number','individually_reachable','search_states','constructions','capped','maximum_edges_found'],maximum=best,example=example)
    (HERE/f'guided-{bank}-{start}-{start+len(stats)}-{cap}.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(bank,start,len(stats),'max',best,'caps',sum(r[-2] for r in stats),'min',min(r[-1] for r in stats),flush=True)
if __name__=='__main__':main(sys.argv[1],*map(int,sys.argv[2:]))
