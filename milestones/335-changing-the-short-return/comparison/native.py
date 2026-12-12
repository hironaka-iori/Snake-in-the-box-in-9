"""Classify every induced native return separated from the unchanged components."""
from collections import Counter
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent


def main():
    out={}
    for filename in ('q6','q7','q7-trim'):
        d=json.loads((HERE/f'{filename}.json').read_bytes())
        fixed={u for q in d['other_native'] for u in q}
        optional={v for v in range(1<<d['n']) if v>>d['axis']&1==d['side'] and
                  all((v^u).bit_count()>=2 for u in fixed)}
        paths=[]
        def extend(q):
            if len(q)==1 or q[0]<q[-1]:paths.append(q)
            for v in sorted(optional-set(q)):
                if (v^q[-1]).bit_count()==1 and all((v^u).bit_count()!=1 for u in q[:-1]):
                    extend(q+[v])
        for v in sorted(optional):extend([v])
        counts=Counter(len(q)-1 for q in paths)
        assert max(counts)==len(d['long'])-1
        assert any(set(q)==set(d['long']) for q in paths) and any(set(q)==set(d['short']) for q in paths)
        out[filename]=dict(available=sorted(optional),counts=counts,
                      longest=[q for q in paths if len(q)==len(d['long'])],
                      one_shorter=[q for q in paths if len(q)==len(d['short'])])
    (HERE/'native-options.json').write_text(json.dumps(out,indent=1)+'\n')


if __name__=='__main__':main()
