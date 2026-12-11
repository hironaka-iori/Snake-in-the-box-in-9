"""Find return crossings absent even from the union of the aligned far supports."""
from collections import Counter
from pathlib import Path
import gzip
import json

HERE=Path(__file__).resolve().parent
PREVIOUS=HERE.parent/'331-rebuilding-the-longer-return'


def read(p):
    return json.loads(gzip.decompress(p.read_bytes()))


if __name__=='__main__':
    masks=read(HERE/'archive/far-alignments.json.gz')
    union=0
    for row in masks:
        union |= int(row['far_hex'],16)
    paths=read(PREVIOUS/'maximum-59.json.gz')
    geometry=read(PREVIOUS/'geometry/classification.json.gz')
    eligible=next(s['ids'] for s in geometry['extensions'] if s['added_to_35'] and s['added_to_12'])
    absent={i:[256+v for v in (p[0],p[-1]) if not ((union>>v)&1)] for i,p in enumerate(paths)}
    excluded={i:v for i,v in absent.items() if v}
    assert all(len(absent[i])==1 for i in eligible)
    counts=Counter(absent[i][0] for i in eligible)
    group=next(g for g in geometry['exchange_components'] if g['old_members'])
    old=set(group['members'])
    data=dict(distinct_supports=len(masks),union_size=union.bit_count(),
              missing_opposite_vertices=[256+v for v in range(256) if not ((union>>v)&1)],
              blocked=excluded,blocked_old=len(old&excluded.keys()),
              blocked_outside=len(excluded.keys()-old),required_when_193=dict(sorted(counts.items())))
    (HERE/'missing-ports.json').write_text(json.dumps(data,separators=(',',':'))+'\n',
                                          encoding='ascii',newline='\n')
    print(data['union_size'],len(excluded),data['blocked_old'],data['blocked_outside'],dict(counts))
