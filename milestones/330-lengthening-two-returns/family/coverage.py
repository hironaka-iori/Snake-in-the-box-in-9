"""Count the exact representative sets and identify their saved refutations."""
from hashlib import sha256
from collections import defaultdict
import gzip
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
OLD=HERE.parents[1]/'329-moving-a-return-port'
read=lambda p:json.loads(p.read_bytes())
source=read(OLD/'longer-short-families.json')
earlier={source['original_long_representative'],*source['groups']['one']}
all_ids=earlier|set(source['groups']['further'])
assert len(earlier)==7 and len(all_ids)==348
ledger=read(HERE/'results.json')
proofs={}
covered=set()
for result in ledger:
    if result['status']!='excluded':
        continue
    assert result['minimum']<=192 and result['colour'] is None
    assert result['replay'].startswith('VERIFIED UNSAT ')
    p=HERE/'proofs'/result['proof']
    assert p.name==result['cnf_sha256']+'.lrat.gz'
    assert set(result['ids'])<=all_ids
    covered.update(result['ids'])
    proofs[p.name]=dict(ids=result['ids'],minimum=result['minimum'],compressed_bytes=p.stat().st_size,
                        sha256=sha256(p.read_bytes()).hexdigest())
assert {p.name for p in (HERE/'proofs').glob('*.gz')}==set(proofs)
remaining=sorted(all_ids-earlier-covered)
data=json.loads(gzip.decompress((OLD/'geometry/iterations/records-any.json.gz').read_bytes()))
groups=defaultdict(list)
for i in sorted(all_ids):
    tips=tuple(sorted(data['states'][i]['ports'][0]))
    groups[tips].append(i)
closed_pairs={','.join(map(str,k)):ids for k,ids in groups.items() if set(ids)<=covered|earlier}
report=dict(old_exclusions=sorted(earlier),new_exclusions=sorted(covered),
            total_excluded=len(earlier|covered),remaining=len(remaining),open_ids=remaining,
            distinct_long_tip_pairs=len(groups),excluded_long_tip_pairs=closed_pairs,
            completed_trials=len(ledger),timed_out_trials=sum(r['status']=='open' for r in ledger),
            compressed_bytes=sum(r['compressed_bytes'] for r in proofs.values()),proofs=proofs)
(HERE/'coverage.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
print({k:report[k] for k in ('total_excluded','remaining','compressed_bytes','timed_out_trials')})
