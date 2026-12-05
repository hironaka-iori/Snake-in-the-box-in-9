"""Rebuild an unrestricted bridge between two freely relifted projected arms."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from joins import HERE, CSC, source
from folded_lift import check_path


def run(bank, start, stop, removed, gain, cutset, choices, nodecap, options):
    donors=source(bank,start,stop)[2]
    add=removed+gain
    if removed<1 or add<2:
        raise ValueError('the two fixed tips must be nonconsecutive')
    rows=[]
    with TemporaryDirectory() as tmp:
        d=Path(tmp);exe=d/'bridge.exe'
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',HERE/'FreeBridge.cs'],check=True)
        known=set()
        outside='outside' in options
        partner=next((int(v[5:]) for v in options if v.startswith('mate=')),None)
        if outside:
            from ports import key
            target=len(donors[0])-1+gain
            archive,count={191:('records',131),190:('near190',1042)}[target]
            known.update(bytes(key(q)) for q in source(archive,0,count)[2])
            (d/'archive').write_text('\n'.join(''.join(chr(97+t) for t in q) for q in sorted(known)))
        for idx,host in enumerate(donors,start):
            right=host if partner is None else source(bank,partner,partner+1)[2][0]
            if 'reverse' in options:
                right=right[::-1]
            if cutset=='all':
                cuts=list(range(len(host)-removed))
            elif cutset=='centre':
                cuts=sorted({(len(host)-1-removed)//2,(len(host)-removed)//2})
            else:
                cuts=list(map(int,cutset.split(',')))
            (d/'host').write_text(','.join(map(str,host)))
            (d/'right').write_text(','.join(map(str,right)))
            command=[exe,d/'host',d/'out',removed,add,','.join(map(str,cuts)),choices,nodecap]
            command.extend([d/'archive' if outside else '-',d/'right','swaps' if 'swaps' in options else 'identity'])
            results=subprocess.check_output(list(map(str,command)),text=True)
            counts=list(map(int,results.split()))
            examples=[]
            placements=[]
            for line in (d/'out').read_text().splitlines():
                if line.startswith('P '):
                    placements=list(map(int,line[2:].split(',')))
                    continue
                _,a,b,i,x,y,vertices=line.split();a,b,i,x,y=map(int,(a,b,i,x,y))
                q=list(map(int,vertices.split(',')));check_path(q,9)
                if outside:
                    assert bytes(key(q)) not in known
                assert len(q)==len(host)+gain
                old=[((v&((1<<b)-1))|((v>>(b+1))<<b))^(((v>>b)&1)<<a) for v in host]
                suffix=[((v&((1<<b)-1))|((v>>(b+1))<<b))^(((v>>b)&1)<<a) for v in right]
                suffix=[v^((1<<x)^(1<<y)) if ((v>>x)^(v>>y))&1 else v for v in suffix]
                new=[(v&255)^(((v>>8)&1)<<a) for v in q]
                assert new[:i+1]==old[:i+1]
                shift=new[i+add]^suffix[i+removed]
                assert new[i+add:]==[v^shift for v in suffix[i+removed:]]
                examples.append(dict(fold=[a,b],cut=i,shift=shift,swap=[x,y],vertices=q))
            row=dict(donor=idx,cuts=cuts,translations_passing_geometry=counts[0],consistent_arms=counts[1],
                     sheet_choices_examined=counts[2],bridge_nodes=counts[3],unresolved_placements=counts[4],
                     successful_placements=counts[5],positive_placements=placements,archive_hits=counts[6],witnesses=examples)
            rows.append(row)
            if examples and len(examples[0]['vertices'])>=193:
                (HERE/'longer-snake.json').write_text(json.dumps(dict(edges=len(examples[0]['vertices'])-1,
                    vertices=examples[0]['vertices'],bank=bank,source_index=idx,removed=removed))+'\n')
                break
    record=dict(bank=bank,requested=[start,stop],removed=removed,added=add,cutset=cutset,
                maximum_sheet_choices=choices,bridge_nodes_per_sheet=nodecap,excluded_archive=len(known),
                suffix_options=options,donors=rows)
    stem=f'free-{bank}-{start}-{stop}-{removed}-{gain}-{cutset}-{choices}-{nodecap}'+''.join('-'+v.replace('=','') for v in options)
    (HERE/(stem+'.json')).write_text(json.dumps(record,separators=(',',':'))+'\n')
    print(stem,'cases',len(rows),'unresolved',sum(r['unresolved_placements'] for r in rows),
          'positive',sum(r['successful_placements'] for r in rows),
          'nodes',sum(r['bridge_nodes'] for r in rows),flush=True)


if __name__=='__main__':
    bank,start,stop,k,gain,cuts,choices,cap,*options=sys.argv[1:]
    run(bank,int(start),int(stop),int(k),int(gain),cuts,int(choices),int(cap),options)
