"""Joint unrestricted bridges, with a durable receipt for every finished placement."""
import gzip
import json
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path
from bridges import HERE, catalogue, records, verify_path
from three import CSC


def main(bank, start, stop, target, cap):
    dimension,targets,_=catalogue(dict(eight='eight98',even='near190',odd='records')[bank])
    positions={}; seen=set()
    prefix=f'native-{bank}-{start}-{stop}-to{target}-cap{cap}'
    receipt=HERE/(prefix+'.tsv')
    with tempfile.TemporaryDirectory() as raw:
        folder=Path(raw); source=folder/'input'; exe=folder/'bridge.exe'
        with source.open('w') as out:
            for index,row in enumerate(records('new-'+bank)):
                if index<start:continue
                if index>=stop:break
                s,_,_,v=row['target_ports']; e=row['release']; where=row['record']
                chart=tuple(sorted(((s,v),tuple(row['target_gap']))))
                key=(where,chart)
                if key in seen:continue
                seen.add(key)
                donor_chart=sorted((row['interval'],[e-1,e+1]))
                def fixed_parts(q, c):
                    (l,r),(a,b)=c
                    return (q[:l+1],q[r:a+1],q[b:])
                assert fixed_parts(row['donor'],donor_chart)==fixed_parts(targets[where],chart)
                positions[index]=(where,chart)
                fields=['%d'%index,','.join(str(i) for edge in donor_chart for i in edge),','.join(map(str,row['donor']))]
                out.write(' '.join(fields)+'\n')
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',HERE/'TwoPaths.cs'],check=True)
        subprocess.run(list(map(str,[exe,source,receipt,dimension,target,cap])),check=True)
    counts=Counter();expanded=0; witness=None
    for line in receipt.read_text().splitlines():
        tag,index,*rest=line.split();index=int(index)
        if tag=='W':
            q=list(map(int,rest[0].split(',')));verify_path(q,dimension)
            where,chart=positions[index]
            (l,r),(a,b)=chart;orig=targets[where]
            assert q[:l+1]==orig[:l+1] and q[-(len(orig)-b):]==orig[b:]
            split=q.index(orig[r]);assert q[split:split+a-r+1]==orig[r:a+1]
            assert len(q)-1>=target
            witness=dict(donor=index,record=where,original_intervals=chart,edges=len(q)-1,path=q)
            if dimension==9 and len(q)>192:
                (HERE/'longer-snake.json').write_text(json.dumps(witness))
        elif tag=='S':
            upper,states,status=rest
            assert int(upper)>=len(targets[positions[index][0]])-1
            counts[status]+=1;expanded+=int(states)
    assert sum(counts.values())==len(seen) or witness
    (HERE/(prefix+'.json')).write_text(json.dumps(dict(bank=bank,donors=[start,stop],target=target,
        cap=cap,distinct_charts=len(seen),count=counts,nodes=expanded,witness=witness),separators=(',',':'))+'\n')
    print(prefix,len(seen),counts,expanded,witness and witness['edges'])

if __name__=='__main__':
    main(sys.argv[1],*map(int,sys.argv[2:]))
