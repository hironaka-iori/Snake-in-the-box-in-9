"""Compute the exact best length for every interior gap by anchoring the other donor's endpoint."""
from argparse import ArgumentParser
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess
from grafts import CSC,HERE,read,save,textrow,verify


def main(filename,limit,offset=0):
    data=read(HERE/filename);native=data['native'];opposite=data['opposite'][offset:offset+limit]
    with TemporaryDirectory() as raw:
        d=Path(raw)
        (d/'native').write_text('\n'.join(textrow(r['main'])+' '+textrow(r['returned']) for r in native))
        (d/'far').write_text('\n'.join(textrow(r['path']) for r in opposite))
        exe=d/'replay.exe'
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',HERE/'EndpointReplay.cs'],check=True)
        subprocess.run(list(map(str,[exe,d/'native',d/'far',d/'out'])),check=True)
        rows=(d/'out').read_text().splitlines()
    count,port_orders,valid_bridges=map(int,rows[0].split())
    assert count==len(native)*len(opposite)*16*40320
    answer={}
    for line in rows[1:]:
        fields=line.split()
        kind,length,n,f,tr=map(int,fields[:5]);a,b,c,e=map(int,fields[5].split(','))
        perm=list(map(int,fields[6].split(',')));q=list(map(int,fields[7].split(',')))
        p=opposite[f]['path']
        def fragment(i,j):
            step=1 if i<=j else -1
            return [p[s] for s in range(i,j+step,step)]
        def place(v):return tr^sum(1<<k for bit,k in enumerate(perm) if v&(1<<bit))
        sites=fragment(a,b)+fragment(c,e)
        verify(q,native[n],list(map(place,sites)),length)
        answer['whole' if kind==0 else 'terminal_trim']=dict(edges=length,native=n,donor=f+offset,translation=tr,
            middle_indices=[a,b],terminal_indices=[c,e],axis_permutation=perm,vertices=q,
            candidate_pairs=len(q)*(len(q)-1)//2)
    out=dict(source_file=filename,native_shapes=len(native),donor_offset=offset,opposite_donors=len(opposite),fixed_endpoint_maps=count,
             maps_with_ordered_ports=port_orders,maps_with_clear_bridge=valid_bridges,maximum=answer)
    extra=f'-from-{offset}' if offset else ''
    dest=HERE/f'endpoint-{Path(filename).stem}-{len(opposite)}{extra}.json'
    save(dest,out)
    print(dest.name,'maps',count,'ordered',port_orders,'clear',valid_bridges,
          'maxima',[(k,r['edges']) for k,r in answer.items()],flush=True)


if __name__=='__main__':
    ap=ArgumentParser();ap.add_argument('source');ap.add_argument('--limit',type=int,default=1)
    ap.add_argument('--offset',type=int,default=0)
    args=ap.parse_args();main(args.source,args.limit,args.offset)
