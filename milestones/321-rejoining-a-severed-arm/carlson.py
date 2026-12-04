"""Decide 192-edge paths with Carlson's whole Q8 snake between both outer arms."""
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'282-eight-dimensional-middle-in-the-full-cube'))
import returns
from middles import check, middle_runs, uncontacted


def main(seconds, focus=None):
    inventory = json.loads((HERE.parent/'248-rooted-arm-capacity/parents.json').read_bytes())['rows']
    run, = [r['path'] for r in inventory if r['edges']==98]
    check(run)
    assert middle_runs(run) == [run]
    holes = uncontacted(run)
    assert len(holes) == 3
    assert all((u^v).bit_count()>1 for u,v in combinations(holes,2))
    record = HERE/'carlson-192.json'
    data = json.loads(record.read_bytes()) if record.exists() else dict(
        source="Round 248, sole 98-edge donor", donor=run, holes=holes, decisions={})
    returns.HERE = HERE
    with TemporaryDirectory() as raw:
        scratch = Path(raw)
        native = returns.rebuild.masks.compilers(scratch)
        for size in range(3):
            for chosen in combinations(holes,size):
                for parity in range(2):
                    tag = ('-'.join(map(str,chosen)) or 'none')+'-p'+str(parity)
                    if focus and tag not in focus:
                        continue
                    if data['decisions'].get(tag,{}).get('status') in ('excluded','witness','parity'):
                        continue
                    if any((x.bit_count()&1)!=parity for x in chosen):
                        result = dict(status='parity')
                    else:
                        result = returns.decide(run,list(chosen),[run[0],run[-1]],list(chosen),
                                                parity,scratch,native,seconds)
                        result['cutoff_seconds'] = seconds
                    data['decisions'][tag] = result
                    returns.save(record,data)
                    print(tag,result['status'],flush=True)
                    if result['status']=='witness':
                        check(result['path'])
                        returns.save(HERE/'longer-snake.json',dict(edges=192,vertices=result['path']))
                        return

if __name__=='__main__':
    main(int(sys.argv[1]),sys.argv[2:] or None)
