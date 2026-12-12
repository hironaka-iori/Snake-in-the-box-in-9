"""Identify forty earlier no-extension refutations by labelled native support."""
from hashlib import sha256
from pathlib import Path
import gzip
import json
import re

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
R329=M/'329-moving-a-return-port'
R330=M/'330-lengthening-two-returns/family'
R331=M/'331-rebuilding-the-longer-return'


def read(file):
    raw=file.read_bytes()
    return json.loads(gzip.decompress(raw) if file.suffix=='.gz' else raw)


def proof(row, home):
    name=row['proof']
    assert row['status']=='excluded' and name==row['cnf_sha256']+'.lrat.gz'
    assert re.fullmatch('[0-9a-f]{64}',row['raw_sha256'])
    dims={k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',row['replay'])}
    assert row['replay'].startswith('VERIFIED UNSAT ') and dims['additions']>0
    assert dims['empty_id']>dims['input_clauses']
    size=(home/'proofs'/name).stat().st_size
    assert size>0
    return dict(cnf_sha256=row['cnf_sha256'],variables=dims['variables'],clauses=dims['input_clauses'],
                compressed_bytes=size,minimum=row['minimum'],colour=row['colour'])


def reduced_nodes(supports,order):
    table={}
    def branch(states,level):
        if not states or level==len(order):
            return int(bool(states))
        v=order[level]
        lo=branch([s for s in states if v not in s],level+1)
        hi=branch([s for s in states if v in s],level+1)
        return lo if lo==hi else table.setdefault((level,lo,hi),2+len(table))
    branch(supports,0)
    return len(table)


def inheritance():
    source=R329/'geometry/iterations/records-any.json.gz'
    atlas=read(source)
    source_digest=sha256(source.read_bytes()).hexdigest()
    states=[frozenset(atlas['root_native_runs']['2'])]
    for node in atlas['states'][1:]:
        initial=states[node['parent']]
        if node['run_index']==2:
            assert node['removed'] in initial and node['added'] not in initial
            initial=initial-{node['removed']}|{node['added']}
        states.append(initial)
    first={}
    for i,support in enumerate(states):
        first.setdefault(support,i)
    assert len(first)==348 and len(states)==1044
    longs=[frozenset(p) for p in read(R331/'maximum-59.json.gz')]
    new={rep:longs.index(support) for support,rep in first.items()}
    published=read(R331/'geometry/classification.json.gz')['placements']
    assert new=={r['old_id']:r['id'] for r in published if r['old_id'] is not None}
    short,=read(R331/'maximum-18.json.gz')
    a,b=read(R331/'census.json')['fixed']
    sources=read(R329/'longer-short-families.json')
    single=read(R329/'short-return-73.json')
    assert sources['short']==short==single['groups']['13'][0]['vertices']
    assert single['source_state']==sources['starting_state']==sources['original_long_representative']==73
    assert set(single['fixed_runs']['2'])==states[73]
    assert {frozenset(single['fixed_runs'][k]) for k in ('0','6')}=={frozenset(a),frozenset(b)}
    earlier=sources['groups']['one']
    assert set(earlier)=={i for s,i in first.items() if len(s-states[73])==1}
    assert {frozenset(atlas['root_native_runs'][k]) for k in ('0','6')}=={frozenset(a),frozenset(b)}
    initial={73,*earlier}
    record=read(R330/'coverage.json')
    assert initial==set(record['old_exclusions'])
    inventory=[]
    for name,group,ids in (('short-return-decisions.json','13',[73]),
                           ('longer-short-decisions.json','one',earlier)):
        rows=[r for r in read(R329/name) if r['group']==group and r['status']=='excluded' and r['minimum']==192]
        assert sorted(r['colour'] for r in rows)==[0,1]
        for r in rows:
            assert not r['cycles']
            inventory.append(dict(old=ids,new=sorted(new[i] for i in ids),round=329,**proof(r,R329)))
    checked=set()
    for r in read(R330/'results.json'):
        if r['status']!='excluded':
            continue
        ids=r['ids']
        assert r['family']=='unique-13' and r['minimum']<=192 and r['colour'] is None
        assert r['component_cuts'] and not r['cycle_cuts'] and r['catalogue_sha256']==source_digest
        supports=[set(a+b+short)|states[i] for i in ids]
        assert all(len(s)==99 and 42 not in s and 193 not in s for s in supports)
        assert r['native_parities']==[[50,49]] and all(sum(v.bit_count()%2==0 for v in s)==50 for s in supports)
        order=r['variable_native_sites']
        assert set(order)==set.union(*supports)-set.intersection(*supports) and len(set(order))==len(order)
        assert r['accepted_native_states']==len(set(map(frozenset,supports)))==len(ids)
        assert reduced_nodes(supports,order)==r['bdd_nodes']
        receipt=proof(r,R330)
        listed=record['proofs'][r['proof']]
        assert receipt['variables']==r['variables'] and receipt['clauses']==r['clauses']
        assert listed['ids']==ids and listed['minimum']==r['minimum']
        assert listed['compressed_bytes']==receipt['compressed_bytes']
        inventory.append(dict(old=ids,new=sorted(new[i] for i in ids),round=330,**receipt))
        checked.update(ids)
    assert checked==set(record['new_exclusions']) and not checked&initial
    all_old=initial|checked
    assert len(all_old)==40 and new[0]==392
    return dict(unextended_bare_ids=sorted(new[i] for i in all_old),
                old_to_new={i:new[i] for i in sorted(all_old)},threshold=192,
                atlas_sha256=source_digest,original_refutations=inventory)


if __name__=='__main__':
    result=inheritance()
    (HERE/'inherited.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(result['unextended_bare_ids'])
