"""Classify a prescribed Carlson core in even-length snakes with odd tips."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import sys
from carlson_length import HERE, decide, returns, check

def main(length, seconds):
    original=json.loads((HERE/'carlson-192.json').read_bytes())
    run=original['donor']
    odd=[v for v in original['holes'] if v.bit_count()%2]
    assert len(odd)==1 and not length%2
    record=HERE/f'odd-tips-{length}.json'
    data=json.loads(record.read_bytes()) if record.exists() else dict(edges=length,decisions={})
    with TemporaryDirectory() as raw:
        scratch=Path(raw)
        native=returns.rebuild.masks.compilers(scratch)
        for holes in ([],odd):
            tag='return' if holes else 'no-return'
            if data['decisions'].get(tag,{}).get('status') in ('excluded','witness'):
                continue
            r=decide(run,holes,[run[0],run[-1]],set(holes),[length//2,length//2+1],
                     [0,2],scratch,native,seconds)
            data['decisions'][tag]=r
            returns.save(record,data)
            print(length,tag,r['status'],flush=True)
            if r['status']=='witness':
                check(r['path'])
                return

if __name__=='__main__':
    main(int(sys.argv[1]),int(sys.argv[2]))
