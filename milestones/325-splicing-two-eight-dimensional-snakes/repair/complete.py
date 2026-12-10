"""Exhaust fixed-host forests at all placements surviving the Carlson-pair relaxation."""
from argparse import ArgumentParser
from datetime import datetime,timezone
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys
from repair import HERE,host_for,ordered,read,save,solve
import search


def main(budget,seconds,subset,until):
    ledger=read(HERE.parent/'outside-native.json')[str(budget)]
    assert ledger['complete']
    p=read(HERE.parent/'self-results.json')['labels']['donor-20']
    frames=[tuple(f) for f in ledger['possible_frames']]
    chosen=frames if not subset else [f for j,f in enumerate(frames) if j in subset]
    stem=HERE/f'complete-{budget}.json'
    data=read(stem) if stem.exists() else dict(outside=budget,frames={},source_relaxation=ledger['source_sha256'])
    with TemporaryDirectory() as raw:
        tmp=Path(raw)
        combined=(HERE/'Complete.cpp').read_bytes().replace(b'#include "../forest.cpp"',(HERE.parent/'forest.cpp').read_bytes())
        search.NATIVE=tmp/'Complete.cpp';search.NATIVE.write_bytes(combined)
        exe,digest=search.compiler();assert digest==sha256(combined).hexdigest()
        if data['frames'] and data.get('source_sha256')!=digest:
            raise ValueError('Saved frames were produced with a different mathematical enumeration.')
        out=tmp/'frames';hosts={f:host_for(p,*f) for f in chosen}
        pending=[f for f in chosen if not data['frames'].get(str(f),{}).get('complete')]
        for rank,shift in pending:
            timeout=seconds
            if until:
                now=datetime.now(timezone.utc)
                end=datetime.combine(now.date(),datetime.strptime(until,'%H:%M:%S').time(),tzinfo=timezone.utc)
                timeout=min(timeout,(end-now).total_seconds())
                if timeout<=0:break
            host=hosts[rank,shift];feed=' '.join(map(str,[rank,shift,*sorted(host)]))
            try:
                subprocess.run([str(exe),str(budget),str(out),str(os.getpid())],input=feed,text=True,check=True,timeout=timeout)
            except subprocess.TimeoutExpired:
                print('time limit',rank,shift,flush=True);continue
            masks=set();summary=None
            for line in out.read_text().splitlines():
                tag,*values=line.split();i,t,*x=map(int,values)
                assert (i,t)==(rank,shift)
                if tag=='F':masks.add(tuple(sorted(x)))
                else:
                    assert tag=='S';summary=x
            calls,n,blocked,disconnected,passed=summary
            assert n==blocked+disconnected+passed
            tail=[]
            for omissions in sorted(masks):
                required=host-set(omissions)
                assert len(required)>=193-budget and len(ordered(required))<=budget+1
                result=solve(host,required,budget)
                tail.append(dict(omissions=omissions,**result))
            complete=passed<=10000
            data['frames'][str((rank,shift))]=dict(rank=rank,shift=shift,states=calls,forest_visits=n,
                blocked_endpoint=blocked,disconnected_join_graph=disconnected,passed=passed,
                completions=tail,complete=complete)
            data['source_sha256']=digest
            save(stem,data)
            print(rank,shift,n,blocked,disconnected,passed,'best',max((r['maximum'] or 0 for r in tail),default=None),flush=True)
    data['total_surviving_frames']=len(frames)
    data['complete']=all(data['frames'].get(str(f),{}).get('complete') for f in frames)
    data['witnesses']=[r for frame in data['frames'].values() for r in frame['completions']
                       if (r['maximum'] or 0)>=192]
    save(stem,data)


if __name__=='__main__':
    ap=ArgumentParser();ap.add_argument('budget',type=int);ap.add_argument('--seconds',type=float,default=40)
    ap.add_argument('--frames',type=int,nargs='*')
    ap.add_argument('--until')
    args=ap.parse_args();main(args.budget,args.seconds,args.frames,args.until)
