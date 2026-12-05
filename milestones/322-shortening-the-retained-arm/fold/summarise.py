"""Summarise saved finite decisions and independently check positive placement keys."""
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path

here=Path(__file__).resolve().parent
read=lambda path:json.loads(path.read_bytes())
joins=defaultdict(lambda:dict(cases=0,survivors=0,lifts=0,splits=[]))
for path in sorted(here.glob('joins-*.json')):
    data=read(path)
    row=joins[(data['bank'],data['edges'],data['bridge'])]
    row['cases']+=data['labelled_cases']
    row['survivors']+=data['passing_split_contact']
    row['lifts']+=data['liftable_cases']
    row['splits'].append(data['arm_edges'])
decisions=[]
for path in sorted(here.glob('free-*.json')):
    d=read(path);rows=d['donors']
    decisions.append(dict(ledger=path.name,range=d['requested'],examined=len(rows),bank=d['bank'],
                          old_edges=d['removed'],new_edges=d['added'],
                          fixed_suffix=d.get('suffix_options',[]),archive_excluded=d.get('excluded_archive',0),
                          open=sum(r['unresolved_placements'] for r in rows),
                          positive=sum(r['successful_placements'] for r in rows),
                          nodes=sum(r['bridge_nodes'] for r in rows)))
comparisons=[]
for p in sorted(here.glob('edits-*.json')):
    d=read(p)
    if 'positive_placements' not in d:continue
    for item in decisions:
        if (item['bank'],item['range'],item['old_edges'],item['new_edges'],item['fixed_suffix'])!=(
                d['bank'],d['range'],d['removed'],d['added'],[]):continue
        if item['archive_excluded'] or item['open']:continue
        alt=read(here/item['ledger'])
        if any('positive_placements' not in r for r in alt['donors']):continue
        for row in alt['donors']:
            assert row['positive_placements']==d['positive_placements'].get(str(row['donor']),[])
        comparisons.append(dict(projected=p.name,physical=item['ledger'],donors=len(alt['donors']),
                                successful_placements=item['positive']))
sources=['248-rooted-arm-capacity/parents.json','276-partners-of-optimal-arms/input-arms.json']
archive=here.parents[2]/'work/bank9.json'
report=dict(join_decisions=[dict(bank=k[0],edges=k[1],bridge=k[2],**v) for k,v in joins.items()],
            free_bridge=decisions,independent_placement_comparisons=comparisons,
            sources={p:sha256((here.parents[1]/p).read_bytes()).hexdigest() for p in sources},
            record_archive_sha256=sha256(archive.read_bytes()).hexdigest())
(here/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
print(report['independent_placement_comparisons'])
