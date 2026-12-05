"""Freely rebuild both ends of the explicit three-crossing constructions."""
from collections import Counter
from datetime import datetime, timezone
import json
from pathlib import Path
import sys
from time import monotonic

from folded_lift import check_path
from joins import HERE
sys.path.insert(0,str(HERE.parent/'audit'))
from two_facet_core import Rebuild


def main(seconds):
    seeds={}
    for f in HERE.glob('returns-return-seeds-*.json'):
        for row in json.loads(f.read_bytes())['witnesses']:
            q=tuple(row['vertices'])
            seeds.setdefault(q,row['native_windows'])
    bank=sorted(seeds,key=lambda p:(-len(p),p))
    best=len(bank[0])-1;witness=list(bank[0]);source=seeds[bank[0]]
    deadline=monotonic()+seconds
    cases=[];totals=Counter()
    for trim in (0,2,4,6,8,10,12,14,16,18,20,23,26,29,32,35):
        for q in bank:
            if monotonic()>=deadline:break
            end=len(q)-trim
            if end<1 or q[end-1]<256:continue
            # Preserve the main run, returned run, and its departure.
            if sum((u^v)==256 for u,v in zip(q[:end],q[1:end]))!=3:continue
            worker=Rebuild(best,90000,deadline=min(deadline,monotonic()+1.25))
            capped=False
            try:worker.run(list(q[:end]))
            except TimeoutError:capped=True
            except StopIteration:pass
            if worker.witness:
                best=worker.best;witness=worker.witness;source=seeds[q];check_path(witness,9)
                assert any(witness[j:j+end]==list(q[:end]) for j in range(len(witness)-end+1))
            totals.update(worker.counts)
            cases.append([len(q)-1,trim,capped])
        if monotonic()>=deadline or best>=192:break
    check_path(witness,9)
    result=dict(edges=best,vertices=witness,native_windows=source,initial_shapes=len(bank),
                counts=totals,seconds_requested=seconds,cases=cases)
    (HERE/'regrown-return.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    print('edges',best,'native windows',source,'cases',len(cases),'capped',sum(c[2] for c in cases))


if __name__=='__main__':
    main(float(sys.argv[1]))
