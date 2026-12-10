"""Summarise which labelled donor intervals have all-length exclusions."""
from collections import Counter
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent


def read(path):
    return json.loads(path.read_bytes())


def coverage():
    geometry=read(HERE.parent/'native/geometry-91.json')
    base=read(HERE.parent/'native/decisions-91.json')
    longer=read(HERE.parent/'native/minimal-candidates.json')
    evidence=read(HERE/'minimal-decisions.json')
    def proved(row, path):
        return (row.get('status')=='excluded' and row['replay'].startswith('VERIFIED UNSAT ')
                and (path/'proofs'/row['proof']).is_file())
    base_covered=Counter(row['mask'] for row in base.values()
        if row['status']=='parity' or proved(row,HERE.parent/'native'))
    totals=Counter()
    completed=[]
    per_window={}
    for w,data in geometry['windows'].items():
        missed=[h for h in data['masks'] if base_covered[h]!=2]
        expected={f"{h}-{row['target']}-{row['majority']}" for h,span in longer.items()
            if w in span['windows'] for row in span['cases'].values()}
        missing=sorted(k for k in expected if not proved(evidence.get(k,{}),HERE))
        if not missed and not missing:
            completed.append(w)
        per_window[w]=dict(fixed_length_masks=len(data['masks']),missing_base_masks=sorted(missed),
                           minimal_cases=len(expected),missing_minimal_cases=missing)
    for row in evidence.values():
        totals[row['status']]+=1
    return dict(closed_windows=completed,closed_windows_count=len(completed),total_windows=len(per_window),
                longer_evidence=dict(totals),windows=per_window)


if __name__=='__main__':
    summary=coverage()
    (HERE/'coverage.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='utf8',newline='\n')
    print({k:v for k,v in summary.items() if k!='windows'})
