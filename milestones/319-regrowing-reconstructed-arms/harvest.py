"""Recover all distinct 190- and 191-edge outputs of the completed 315 census."""
from pathlib import Path
import json,sys,tempfile,subprocess
HERE=Path(__file__).resolve().parent
PREV=HERE.parent/'315-rebuilding-inverse-donors/search'
sys.path.insert(0,str(PREV))
from forward import new_donors,ROUND314
from three import CSC,checked,source
sys.path.insert(0,str(ROUND314.parent/'313-three-coordinate-intervals/ports'))
from ports import key
def main(mode):
    paths=new_donors('new-even',0,1495);shapes={};seen=0
    with tempfile.TemporaryDirectory() as temp:
        t=Path(temp);exe=t/'all.exe';inp=t/'input';out=t/'found';base=t/'Three.cs';ends=t/'Ends.cs'
        txt=(ROUND314/'search/Three.cs').read_text('ascii').replace('class Three {','partial class Three {',1)
        txt=txt.replace('if(edges<=best)return;best=edges;var p=', 'var p=')
        txt=txt.replace('output.WriteLine("W "', 'BothEnds(p);if(edges<=best)return;best=edges;output.WriteLine("W "')
        base.write_text(txt);ends.write_text((PREV/'Ends.cs').read_text().replace('if(edges>extendedBest){','if(edges>=190){'))
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',base,ends],check=True)
        inp.write_text('\n'.join(','.join(map(str,p)) for p in paths))
        subprocess.run(list(map(str,[exe,inp,out,9,192,100000,mode])),check=True)
        with out.open() as f:
            for line in f:
                if line.startswith('X '):
                    _,d,l,r,w=line.split();p=list(map(int,w.split(',')));seen+=1
                    k=key(p)
                    if k not in shapes:checked(p,9);shapes[k]=dict(donor_rank=int(d),extended=[int(l),int(r)],vertices=p)
    data=dict(mode=mode,placements=seen,shapes=len(shapes),paths=list(shapes.values()))
    (HERE/f'seeds-{mode}.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
    print(mode,seen,len(shapes))
if __name__=='__main__':main(sys.argv[1])
