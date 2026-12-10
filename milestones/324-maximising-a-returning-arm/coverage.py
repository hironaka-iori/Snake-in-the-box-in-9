"""Combine exact lengths, crossing choices and the inherited 191 upper bound."""
from pathlib import Path
from itertools import groupby
import json

here=Path(__file__).resolve().parent
read=lambda name:json.loads((here/name).read_bytes())
exact=read('exact-lengths.json')
threshold=read('thresholds.json')
masks=read('native-59-5-91.json')

def proved(row):
    return (row.get('status')=='excluded' and row.get('replay') and
            (here/'proofs'/row['proof']).stat().st_size>0)

out={}
for mask in masks:
    bound=191
    decisions={}
    row=exact.get(mask,{})
    for length in range(191,178,-1):
        cases=[]
        for q in ([0] if length%2 else [0,1]):
            key=f'{length}-{q}'
            if proved(row.get(key,{})):
                cases.append([key])
            else:
                cases.append([f'{key}-port{p}' for p in (1,2,3) if proved(row.get(f'{key}-port{p}',{}))])
        decisions[str(length)]=cases
        if bound==length and all(len(c)==3 or (len(c)==1 and '-port' not in c[0]) for c in cases):
            bound=length-1
    lower=max((r.get('edges',0) for r in threshold.get(mask,{}).values()), default=0)
    attained=[len(r['path'])-1 for r in row.values() if r.get('status')=='witness']
    out[mask]=dict(upper=bound,best_solver_witness=max([lower]+attained),exact_exclusions=decisions)
record=dict(window='59-5-91',upper=max(r['upper'] for r in out.values()),lower=max(
    r['best_solver_witness'] for r in out.values()),native_masks=out,
    inheritance='Round 323 excludes all lengths of at least 192 for this window and return.')
(here/'coverage.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf8',newline='\n')
print(record['lower'],record['upper'])
