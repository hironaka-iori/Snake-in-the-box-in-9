"""Independently place all six Palani Q7 optima on one prescribed native occupation."""
from collections import Counter
from itertools import groupby,permutations
from pathlib import Path
import json
from witnesses import checked

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]


def main():
    d=json.loads((HERE/'q7-ceiling.json').read_bytes())
    site=d['axis'];wanted=d['side'];p=d['parent']
    N={v for v in p if (v>>site)&1==wanted}
    blocks=[list(g) for _,g in groupby(p,lambda v:(v>>site)&1)]
    locks={j:frozenset(blocks[j]) for j in (2,4,6)}
    archive=json.loads((M/'270-optimal-seven-dimensional-arms/palani-q7.json').read_bytes())['paths']
    rows=[]
    for name,entry in archive.items():
        q=entry['q7_parent'];checked(q,7)
        for axis in range(7):
            for side in (0,1):
                near=[v for v in q if (v>>axis)&1==side]
                if len(near)!=len(N):continue
                free_axes=[i for i in range(7) if i!=axis]
                for images in permutations(i for i in range(7) if i!=site):
                    axes=dict(zip(free_axes,images))|{axis:site}
                    # Fix the translation of the first source-native vertex.
                    # One of the |N| prescribed native vertices is its image.
                    x=near[0]
                    def transform(v):
                        return sum(1<<axes[k] for k in range(7) if (v^x)>>k&1)
                    rel=[transform(v) for v in near]
                    for anchor in N:
                        if not all(anchor^u in N for u in rel):continue
                        r=[anchor^transform(v) for v in q]
                        checked(r,7)
                        groups=[list(g) for _,g in groupby(r,lambda v:(v>>site)&1)]
                        middle={frozenset(g) for g in groups[1:-1] if (g[0]>>site)&1!=wanted}
                        rows.append(dict(palani=name,source_axis=axis,source_side=side,
                                target_of_first_native=anchor,axes=[axes[i] for i in range(7)],
                                kept=[j for j,g in locks.items() if g in middle],vertices=r))
    results=json.loads((HERE/'q7-ports.json').read_bytes())
    for r in results:
        brute={frozenset(p) for p in r['paths'] if len(p)==51}
        bank={frozenset(row['vertices']) for row in rows if set(r['kept'])<=set(row['kept'])}
        assert brute==bank
    print(len(rows),Counter(tuple(row['kept']) for row in rows))
    (HERE/'q7-placed-optima.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')


if __name__=='__main__':main()
