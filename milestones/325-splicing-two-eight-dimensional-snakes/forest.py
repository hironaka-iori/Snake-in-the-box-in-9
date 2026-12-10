"""Replay the outside-site bounds natively and extend them to larger omission budgets."""
import argparse
from datetime import datetime, timezone
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import search
from search import HERE, read, save

def components(sites):
    left=set(sites)
    out=[]
    while left:
        start=left.pop()
        part=[start]
        for v in part:
            new=left.intersection(v^(1<<a) for a in range(9))
            left-=new
            part.extend(sorted(new))
        assert sum(sum((v^(1<<a)) in part for a in range(9)) for v in part)==2*(len(part)-1)
        assert all(sum((v^(1<<a)) in part for a in range(9))<=2 for v in part)
        out.append(part)
    return out

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--outside',nargs='+',type=int,required=True)
    ap.add_argument('--until',required=True)
    ap.add_argument('--stride',type=int,default=2520)
    args=ap.parse_args()
    if datetime.now(timezone.utc).strftime('%H:%M:%S')>=args.until:
        return
    search.NATIVE=HERE/'forest.cpp'
    exe,src=search.compiler()
    primary=read(HERE/'self-results.json')
    donor=primary['labels']['donor-20']
    hist=primary['cases']['donor-20|donor-20|188']['histogram']
    dest=HERE/'outside-native.json'
    ledger=read(dest) if dest.exists() else {}
    with TemporaryDirectory() as tmp:
        out=Path(tmp)/'candidates.txt'
        for k in args.outside:
            row=ledger.setdefault(str(k),dict(outside=k,rank_end=0,candidate_frames=0,
                examined=0,states=0,possible_frames=[],example=None,source_sha256=src))
            assert row['source_sha256']==src
            row['candidate_frames']=sum(int(c) for i,c in hist.items() if int(i)<=2*(5+k)+1)
            while row['rank_end']<40320:
                now=datetime.now(timezone.utc)
                end=datetime.combine(now.date(),datetime.strptime(args.until,'%H:%M:%S').time(),tzinfo=timezone.utc)
                seconds=(end-now).total_seconds()
                if seconds<1:
                    return
                start=row['rank_end'];stop=min(start+args.stride,40320)
                try:
                    subprocess.run([str(exe),str(k),str(start),str(stop),str(out),str(os.getpid())],
                                   input=' '.join(map(str,donor)),text=True,check=True,timeout=seconds)
                except subprocess.TimeoutExpired:
                    return
                for line in out.read_text().splitlines():
                    tag,*values=line.split()
                    if tag=='P':
                        rank,n,ok,states=map(int,values)
                        row['examined']+=n
                        row['states']+=states
                    elif tag=='W':
                        rank,t,overlap,n,*sites=map(int,values)
                        row['possible_frames'].append([rank,t])
                        assert len(sites)==len(set(sites))==n and n>=193-k
                        if row['example'] is None:
                            parts=components(sites)
                            assert len(parts)<=k+1
                            row['example']=dict(rank=rank,shift=t,occupied_components=parts)
                    else:
                        raise ValueError(tag)
                row['rank_end']=stop
                row['complete']=stop==40320
                if row['complete']:
                    assert row['examined']==row['candidate_frames']
                save(dest,ledger)
            print(k,row['examined'],len(row['possible_frames']),flush=True)

if __name__=='__main__':
    main()
