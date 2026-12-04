"""Seek 192 while retaining each of the successful 96-edge donors internally."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import sys
from carlson import HERE, check, middle_runs, uncontacted, returns


def main(seconds):
    rows=json.loads((HERE.parent/'248-rooted-arm-capacity/parents.json').read_bytes())['rows']
    record=HERE/'successful-96-at192.json'
    data=json.loads(record.read_bytes()) if record.exists() else {}
    returns.HERE=HERE
    with TemporaryDirectory() as raw:
        scratch=Path(raw)
        native=returns.rebuild.masks.compilers(scratch)
        for donor in (30,49,59):
            run,=[r['path'] for r in rows if r['donor_index']==donor]
            assert len(run)==97 and middle_runs(run)==[run] and uncontacted(run)==[]
            for parity in (0,1):
                key=f'{donor}-p{parity}'
                if data.get(key,{}).get('status') in ('excluded','witness'):
                    continue
                r=returns.decide(run,[],[run[0],run[-1]],[],parity,scratch,native,seconds)
                data[key]=r
                returns.save(record,data)
                print(key,r['status'],flush=True)
                if r['status']=='witness':
                    check(r['path'])
                    returns.save(HERE/'longer-snake.json',dict(edges=192,vertices=r['path']))
                    return

if __name__=='__main__':
    main(int(sys.argv[1]))
