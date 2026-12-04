"""Reorient a contiguous interval between prescribed one-edge connections."""
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
M = HERE.parent
sys.path.insert(0, str(M / "313-three-coordinate-intervals/ports"))
from ports import CSC, small, source
from verify_records import verify_path


def brute(path, n, mode):
    """Independent small-cube enumeration of every isometry on every interval."""
    found = set()
    for l in range(len(path)-2):
        for r in range(l+2,len(path)):
            for pi in permutations(range(n)):
                def transform(x):
                    return sum((1<<b) for k,b in enumerate(pi) if x&(1<<k))
                for b in range(n):
                    a=1<<b
                    q=path[:l+1]+[path[l]^a^transform(path[l]^v) for v in path[l:r+1]]+path[r:]
                    right=q[r+1]^path[r]
                    if right.bit_count()!=1 or (right!=a)!=(mode=="different"):continue
                    if len(set(q))!=len(q):continue
                    if any((x^y).bit_count()<=1 for i,x in enumerate(q) for y in q[i+2:]):continue
                    found.add((l,r,a,tuple(q)))
    return found


def run(bank,start,stop,mode="same"):
    exhaust = bank=='four'
    if exhaust:
        n=4;paths=small(n,5)
    elif bank=='eight96':
        n=8;paths=[r["path"] for r in json.loads((M / "248-rooted-arm-capacity/parents.json").read_bytes())["rows"] if r["edges"]==96]
    else:
        n,_,paths=source(bank,start,stop)
    if bank in ('four','eight96'):paths=paths[start:stop]
    with TemporaryDirectory() as d:
        d=Path(d);exe=d/'rotate.exe';inp=d/'input';out=d/'output'
        inp.write_text('\n'.join(','.join(map(str,p)) for p in paths))
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",HERE/"Rotate.cs"],check=True)
        subprocess.run(list(map(str,[exe,inp,out,n,10000000,"all" if exhaust else "stop",mode])),check=True)
        rows=[];certs=[];emitted=set()
        for line in out.read_text().splitlines():
            tag,*w=line.split()
            if tag=="S":rows.append(list(map(int,w)));continue
            di,l,r,old,new,old_right,new_right=map(int,w[:7]);pi=list(map(int,w[7].split(',')));q=list(map(int,w[8].split(',')));p=paths[di]
            verify_path(p,n);verify_path(q,n)
            assert len(q)==len(p)+2 and q[:l+1]==p[:l+1] and q[r+2:]==p[r:]
            assert q[l+1]==p[l]^new and q[r+1]==p[r]^new_right
            assert pi[old.bit_length()-1]==new.bit_length()-1
            assert pi[old_right.bit_length()-1]==new_right.bit_length()-1 and (new!=new_right)==(mode=="different")
            used=[b for b in pi if b>=0];assert len(used)==len(set(used))
            for i in range(l,r):assert q[i+1]^q[i+2]==1<<pi[(p[i]^p[i+1]).bit_length()-1]
            emitted.add((di,l,r,new,tuple(q)))
            certs.append(dict(index=start+di,interval=[l,r],source_bit=old,target_bit=new,right_source_bit=old_right,right_target_bit=new_right,permutation_on_used_axes=pi,vertices=q,donor=p))
        if exhaust:
            expected={(i,l,r,a,q) for i,p in enumerate(paths) for l,r,a,q in brute(p,n,mode)}
            assert expected==emitted,(len(expected),len(emitted))
        totals=[sum(row[j] for row in rows) for j in range(1,8)]
        payload=dict(bank=bank,port_directions=mode,start=start,stop=start+len(rows),dimension=n,
            complete_donor_rows=len(rows) if exhaust or not certs else len(rows)-1,
            exhaustive_small_cube_compared=exhaust,distinct_witness_layouts=len(emitted),
            counts=["donor","intervals","compatible_inner_axes","compatible_outer_axes_after_inner_filter","permutation_charts","search_nodes","capped","emissions"],
            totals=totals,rows=rows,constructions=certs,donor_sha256=sha256(inp.read_bytes()).hexdigest(),
            kernel_sha256=sha256((HERE/'Rotate.cs').read_bytes()).hexdigest())
        (HERE/f"rotate-{bank}-{start}-{start+len(rows)}{'-different' if mode=='different' else ''}.json").write_text(json.dumps(payload,separators=(',',':'))+'\n')
        print(bank,start,len(rows),totals,'distinct=',len(emitted),flush=True)
        if n==9 and certs:(HERE/'longer-snake.json').write_text(json.dumps(certs[0])+'\n')

if __name__=="__main__":run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),*(sys.argv[4:]))
