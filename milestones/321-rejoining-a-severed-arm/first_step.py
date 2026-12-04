"""Partition two-departure, no-return cases by the first opposite-facet edge."""
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
import json
from carlson_length import HERE, decide, returns, check


def main(edges, parity, seconds, port_index):
    context=json.loads((HERE/'carlson-192.json').read_bytes())
    run=context['donor']
    ports=[run[0],run[-1]]
    root=ports[port_index]
    options=[root^(1<<b) for b in range(8) if root^(1<<b) not in run]
    record=HERE/f'first-{edges}-p{parity}-at{root}.json'
    data=json.loads(record.read_bytes()) if record.exists() else dict(
        edges=edges,root=root,options=options,parity=parity,decisions={})
    endpoints=[1,1] if edges%2 else ([2,0] if parity==0 else [0,2])
    populations=[(edges+1)//2+int(not edges%2 and k==parity) for k in (0,1)]
    # If an arm ends immediately on crossing, the rest is an unrestricted
    # terminal Carlson extension at the other end after deleting this one tip.
    # Its one-crossing version (no returns in this case) has at most 187 edges.
    # At 188 even with parity 0, the upstairs port is odd and cannot be a tip.
    assert edges>=189 or (edges==188 and endpoints[((root.bit_count()%2)^1)]==0)
    with TemporaryDirectory() as raw:
        scratch=Path(raw)
        native=returns.rebuild.masks.compilers(scratch)
        for x in options:
            if data['decisions'].get(str(x),{}).get('status') in ('excluded','witness'):
                continue
            result=decide(run,[],ports,[],populations,endpoints,scratch,native,seconds,pin=x)
            data['decisions'][str(x)]=result
            returns.save(record,data)
            print(edges,root,x,result['status'],flush=True)
            if result['status']=='witness':
                check(result['path'])
                return

if __name__=='__main__':
    main(*map(int,sys.argv[1:]))
