"""List all inequivalent one-edge-port donors producing a prescribed target."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import subprocess
import sys
from rotate import HERE, M, CSC, source, verify_path, small, brute
from ports import key


def run(bank,start,stop):
    if bank=="four7":n=4;targets=small(n,7)[start:stop]
    elif bank=="eight98":
        n=8;targets=[r["path"] for r in json.loads((M/"248-rooted-arm-capacity/parents.json").read_bytes())["rows"] if r["edges"]==98][start:stop]
    else:n,_,targets=source(bank,start,stop)
    if n==8:known={key(r["path"]) for r in json.loads((M/"248-rooted-arm-capacity/parents.json").read_bytes())["rows"] if r["edges"]==96}
    elif n==9:known={key(d) for d in source("pool189",0,3754)[2]} if bank=="records" else set()
    else:known={key(d) for d in small(n,5)}
    small_bank=known.copy()
    if n==8:
        archive=json.loads(gzip.decompress((M/"267-fixed-arm-extensions/donor-paths.json.gz").read_bytes()))
        for word,_ in archive:
            bits=bytes.fromhex(word)
            if len(bits)!=96:continue
            path=[0]
            for bit in bits:path.append(path[-1]^(1<<bit))
            known.add(key(path))
        assert len(known)==434 and len(small_bank)==11
    rows=[];all_shapes=set();seen=[set(),set()]
    with TemporaryDirectory() as raw:
        t=Path(raw); exe=t/"unrotate.exe";inp=t/"input";out=t/"output"
        inp.write_text('\n'.join(','.join(map(str,q)) for q in targets))
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',HERE/'Unrotate.cs'],check=True)
        subprocess.run(list(map(str,[exe,inp,out,n])),check=True)
        stub=f"inverse-{bank}-{start}-{start+len(targets)}"
        with gzip.open(HERE/(stub+"-donors.jsonl.gz"),"wt",encoding="utf-8") as f, out.open() as src:
            for line in src:
                tag,*w=line.split()
                if tag=="S":
                    i=int(w[0]);data=[list(map(int,s.split(','))) for s in w[1:-1]]
                    s0,s1=seen
                    assert len(s0|s1)==int(w[-1]) and [len(s0),len(s1)]==data[4]
                    rows.append(dict(target=start+i,cuts=data[0],feasible_cuts=data[1],nodes=data[2],
                        admitted_images=data[3],distinct_by_directions=data[4],total=len(s0|s1),
                        with_known_donor=len((s0|s1)&known),same_only=len(s0-s1),different_only=len(s1-s0)))
                    if n==4:
                        for k,mode in enumerate(("same","different")):
                            expected={key(d) for d in small(4,5) if any(key(q)==key(targets[i]) for l,r,a,q in brute(d,n,mode))}
                            assert seen[k]==expected
                    all_shapes.update(s0|s1);seen=[set(),set()];continue
                i,mode,l,r=map(int,w[:4]);pi=list(map(int,w[4].split(',')));d=list(map(int,w[5].split(',')))
                q=targets[i];verify_path(d,n);assert len(q)==len(d)+2
                assert d[:l+1]==q[:l+1] and d[r-2:]==q[r:]
                assert ((q[l]^q[l+1])!=(q[r]^q[r-1]))==bool(mode)
                used=[b for b in pi if b>=0];assert len(used)==len(set(used))
                for j in range(l+1,r-1):
                    axis=q[j]^q[j+1];assert (1<<pi[axis.bit_length()-1])==d[j-1]^d[j]
                sig=key(d);assert sig not in seen[mode];seen[mode].add(sig)
                row=dict(target=start+i,mode=mode,anchors=[l,r],axis_images=pi,donor=d)
                f.write(json.dumps(row,separators=(',',':'))+'\n')
        payload=dict(bank=bank,range=[start,start+len(targets)],dimension=n,rows=rows,
            target_bank_sha256=sha256(inp.read_bytes()).hexdigest(),source_sha256=sha256((HERE/'Unrotate.cs').read_bytes()).hexdigest(),
            union_donors=len(all_shapes),union_in_known=len(all_shapes&known),known_shapes=len(known),union_in_small_bank=len(all_shapes&small_bank),small_bank_shapes=len(small_bank))
        (HERE/(stub+'.json')).write_text(json.dumps(payload,separators=(',',':'))+'\n')
        print(stub,rows[:2],"union =",len(all_shapes),"in known =",len(all_shapes&known),flush=True)

if __name__=="__main__":run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
