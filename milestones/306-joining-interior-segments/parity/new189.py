"""Compare the 189-edge corner reconstructions with the complete Round 299 and 300 lists."""
from collections import Counter
import gzip
import json
from pathlib import Path
from seedpaths import shape,archive_windows
HERE=Path(__file__).resolve().parent
PRIOR=HERE.parents[1]/'300-recutting-188'
def read(f):
    if f.suffix=='.gz':
        with gzip.open(f,'rt',encoding='utf8') as stream:return json.load(stream)
    return json.loads(f.read_bytes())
def main():
    known=set()
    for f in sorted(PRIOR.glob('level-*.json.gz')):
        if 'level-1.' not in f.name:
            known.update(shape(r['path']) for r in read(f)['paths'] if len(r['path'])==190)
    for name in ('joins','closure'):
        with gzip.open(PRIOR/'tips'/f'{name}-witnesses.jsonl.gz','rt') as stream:
            for line in stream:
                q=json.loads(line)['path']
                if len(q)==190:known.add(shape(q))
    known.update(shape(r['path']) for r in read(PRIOR/'bridges-10.json')['paths'] if len(r['path'])==190)
    assert len(known)==806
    ledger=HERE/'facet188-outside-189-trim0-0-5379-cap0.json'
    rows=[r for r in read(ledger)['witnesses'] if r['catalogue_source'] is None]
    unique={};outside={}
    for r in rows:
        s=shape(r['vertices']);unique.setdefault(s,r)
        if s not in known:outside.setdefault(s,r)
    windows=archive_windows(189)
    independent={s:r for s,r in outside.items() if s not in windows}
    result=dict(archive_windows=len(windows),outside_prior_and_windows=len(independent),source=ledger.name,old_189_pool=2616+len(known),witnesses_outside_299=len(rows),
                distinct_outside_299=len(unique),distinct_outside_300=len(outside),
                representatives=[dict(**r,in_round_300_supplement=s in known) for s,r in unique.items()],
                new=[dict(**r,window_of_190_191=s in windows) for s,r in outside.items()],outside_all=[r for r in independent.values()])
    (HERE/'189-reconstructions.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(len(rows),len(unique),len(outside),Counter(len(r['square_corners']) for r in outside.values()),'outside archive as well',len(independent))
if __name__=='__main__':main()
