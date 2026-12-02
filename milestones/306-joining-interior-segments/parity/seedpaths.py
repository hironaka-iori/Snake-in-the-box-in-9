"""Literal Q9 paths and reproducible donor labels from the facet-joining ledgers."""
from functools import lru_cache
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
sys.path.insert(0,str(M/'300-recutting-188'/'tips'))
from extend import joined_paths,parent_paths
sys.path.insert(0,str(M/'305-rebuilding-the-middle'/'construct'))
from assemble import bank,read


def word(q):
    names={}
    return bytes(names.setdefault(a^b,len(names)) for a,b in zip(q,q[1:]))


def shape(q):
    return min(word(q),word(q[::-1]))


@lru_cache(maxsize=2)
def archive_windows(length):
    donors=bank('all')[2]
    return {shape(q[i:i+length+1]) for q in donors.values() for i in range(len(q)-length)}


def facet_bank(group):
    """Return label -> path, with all outside-archive shapes ordered first."""
    outside=group.endswith('-outside')
    base=group.split('-')[0]
    if base=='facet188':
        length=188
        rows={f'300/level-1.json.gz:{i}':q for i,q in joined_paths(M/'300-recutting-188'/'level-1.json.gz')}
        assert len(rows)==6558
    elif base=='facet189':
        length=189
        r=M/'299-generated-facets'
        rows={}
        for fname,i,q in parent_paths().values():
            round_id=298 if fname=='extended-189-harvest64.json' else 299
            rows[shape(q)]=(f'{round_id}/{fname}:{i}',q)
        for f in [r/'g2-joins-189-0-12918-100000.json',*sorted((r/'generations').glob('level-*.json'))]:
            for i,entry in enumerate(read(f)['paths']):
                q=entry['path'];rows.setdefault(shape(q),(f'299/{f.relative_to(r).as_posix()}:{i}',q))
        rows=dict(rows.values())
        assert len(rows)==2616
    else:raise ValueError(group)
    windows=archive_windows(length)
    new={};known={}
    for label,q in rows.items():
        assert len(q)==length+1
        (known if shape(q) in windows else new)[label]=q
    if length==189:assert len(new)==1434 and len(known)==1182
    if outside:return new
    return {**new,**known}
