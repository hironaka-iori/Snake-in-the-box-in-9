"""Reconstruct a genuine native return with three crossings and a library tail."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from joins import HERE, CSC, paths, windows, source
from folded_lift import check_path


def charts():
    data=json.loads((HERE.parent/'audit/native-return-families.json').read_bytes())
    chartset={}
    for name in data['summary']['92']['after_transfer']:
        for group in data['rows'][name]['groups']:
            if group['inherited']:
                continue
            for row in group['charts']:
                if len(row['ports'])!=3:
                    continue
                run=row['run']
                if run[-1] not in row['ports']:
                    run=run[::-1]
                others=set(row['other']);ends=others.intersection(row['ports'])
                for u in sorted(ends):
                    r=[u]
                    while len(r)<len(others):
                        r.append(next(v for v in others-set(r) if (v^r[-1]).bit_count()==1))
                    assert len(ends)==2 and r[-1] in ends and row['native_tips']==[run[0]]
                    chartset.setdefault((tuple(run),tuple(r)),[]).append(name)
    return list(chartset.items())


def main(bank,edges,target,floor,cap):
    positions=charts()
    donors=paths(bank)
    if bank=='return-seeds':
        extra=[json.loads((HERE.parent/'windows/return-construction.json').read_bytes())['path']]
        for name,idx in [('near190',895),('records',30),('records',36),('records',19)]:
            extra.extend(source(name,idx,idx+1)[2])
        for p in extra:
            for axis in range(9):
                start=0
                for j in range(1,len(p)+1):
                    if j<len(p) and (p[j-1]^p[j])!=1<<axis:
                        continue
                    if j-start>edges:
                        donors.append([((v&((1<<axis)-1))|((v>>(axis+1))<<axis)) for v in p[start:j]])
                    start=j
    guests=windows(donors,edges)
    with TemporaryDirectory() as tmp:
        d=Path(tmp);exe=d/'return.exe'
        def csv(seq):return ','.join(map(str,seq))
        (d/'native').write_text('\n'.join(csv(a)+' '+csv(r) for (a,r),_ in positions))
        (d/'tails').write_text('\n'.join(map(csv,guests)))
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',HERE/'ReturnArms.cs'],check=True)
        subprocess.run(list(map(str,[exe,d/'native',d/'tails',d/'out',target,floor,cap])),check=True)
        witnesses=[]
        for line in (d/'out').read_text().splitlines():
            tag,*fields=line.split()
            if tag=='S':
                fits,nodes,open_count=map(int,fields[:3]);maxima=list(map(int,fields[3].split(',')))
                continue
            c,g,length=map(int,fields[:3]);q=list(map(int,fields[3].split(',')));check_path(q,9)
            (a,r),names=positions[c]
            assert len(q)-1==length and q[:len(a)]==list(a)
            assert [p for p in q if p<256]==list(a+r)
            assert sum((u^v)==256 for u,v in zip(q,q[1:]))==3
            witnesses.append(dict(edges=length,chart=c,native_windows=names,terminal_arm=edges,vertices=q))
            if length>=192:
                (HERE/'longer-snake.json').write_text(json.dumps(witnesses[-1])+'\n')
    result=dict(bank=bank,terminal_edges=edges,target=target,floor=floor,bridge_cap=cap,
                guests=len(guests),labelled_charts=len(positions),relative_permutations=40320,
                compatible_placements=fits,bridge_nodes=nodes,capped_lengths=open_count,
                largest_construction_per_chart=maxima,witnesses=witnesses)
    (HERE/f'returns-{bank}-{edges}-{target}-{floor}-{cap}.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    print('charts',len(positions),'tails',len(guests),'fits',fits,'largest',max(maxima),'capped',open_count)


if __name__=='__main__':
    main(sys.argv[1],*map(int,sys.argv[2:]))
