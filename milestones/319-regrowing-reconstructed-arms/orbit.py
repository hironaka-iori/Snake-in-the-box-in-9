"""Average intersections for all permutations of each disjoint signed coordinate group."""
from regrow import HERE,source,CSC
from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess,sys
def main():
    _,_,paths=source('records',0,131)
    data={}
    with TemporaryDirectory() as raw:
        tmp=Path(raw);exe=tmp/'orbit.exe';inp=tmp/'in';out=tmp/'out'
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',HERE/'Orbit.cs'],check=True)
        inp.write_text('\n'.join(','.join(map(str,p)) for p in paths))
        for shape in sys.argv[1:]:
            subprocess.run([str(exe),str(inp),str(out),shape],check=True)
            lines=out.read_text().splitlines();configs,denom=map(int,lines[0].split());rows=[]
            for line in lines[1:]:
                i,num,weak,groups,phase=line.split()
                rows.append(dict(donor=int(i),minimum_numerator=int(num),at_or_below_130=int(weak),attaining_masks=list(map(int,groups.split(','))),attaining_phase=int(phase)))
            minimum=min(r['minimum_numerator'] for r in rows)
            data[shape]=dict(placements_per_donor=configs,denominator=denom,minimum_numerator=minimum,uniform_intersection_lower_bound=(minimum+denom-1)//denom,
                             unresolved_cases=sum(r['at_or_below_130'] for r in rows),rows=rows)
            print(shape,configs,minimum,denom,data[shape]['uniform_intersection_lower_bound'],data[shape]['unresolved_cases'],flush=True)
    (HERE/('orbit-'+'-'.join(s.replace(',','x') for s in sys.argv[1:])+'.json')).write_text(json.dumps(data,separators=(',',':'))+'\n')
if __name__=='__main__':main()
