"""Measure the opposite omissions when both unordered pairs of return tips change."""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import itertools
import json
import subprocess
from time import monotonic
from repair import HERE, DATA, reconstruct, compiler, check

ADJ=[{v^(1<<b) for b in range(8)} for v in range(256)]


def port_cost(runs,far):
    interior=set().union(*(p[1:-1] for p in runs))
    tips={v for p in runs for v in (p[0],p[-1])}
    removed=far&interior
    neighbours=(far-removed)&set().union(*(ADJ[v] for v in tips))
    # Several retained sites may not use the same horizontal degree at a tip.
    contacts={v:tips&ADJ[v] for v in neighbours}
    for count in range(min(4,len(neighbours)),-1,-1):
        for subset in itertools.combinations(neighbours,count):
            charges=[contacts[v] for v in subset]
            if sum(map(len,charges))==len(set().union(*charges)):
                return len(removed)+len(neighbours)-count,tips
    raise ValueError('empty set is feasible')


def partition():
    source=DATA/'records-any.json.gz'
    data=json.loads(gzip.decompress(source.read_bytes()))
    seed=json.loads((DATA.parent/'catalogue.json').read_bytes())['records-any']['ordered_vertices']
    check(seed)
    assert len(seed)==192 and data['reached_closure']
    far={v-256 for v in seed if v>=256}
    ordered_root=data['root_native_runs']
    root_ports=[{ordered_root[str(j)][0],ordered_root[str(j)][-1]} for j in data['movable_runs']]
    subset={}
    bands={}
    for i,row in enumerate(data['states']):
        runs=reconstruct(data,i)
        movable=[runs[j] for j in data['movable_runs']]
        tips=[{p[0],p[-1]} for p in movable]
        assert tips==[set(pair) for pair in row['ports']]
        if any(u==v for u,v in zip(tips,root_ports)):
            continue
        lower,ports=port_cost(movable,far)
        subset[i]=(set().union(*runs.values()),{256+v for v in ports},lower)
        bands.setdefault(lower,[]).append(i)
    old=json.loads((DATA/'replay.json').read_bytes())['records-any']['length_192_port_bounds']['both_tip_pairs']
    assert {str(k):v for k,v in bands.items()}==old['ids_by_minimum_drops'] and len(subset)==343
    summary=dict(seed='records-any',source_sha256=sha256(source.read_bytes()).hexdigest(),
                 labelled_states=len(data['states']),changed_tip_pairs=len(subset),states_by_required_omissions=bands)
    (HERE/'both-tips-partition.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='utf8',newline='\n')
    return subset,{256+v for v in far}


def group_exclusions():
    folder=HERE.parent/'closure'
    rows=json.loads((folder/'results.json').read_bytes())
    result={}
    for row in rows:
        if row['family']!='records-any' or not row['ids'] or row['minimum']>192 or row['colour'] is not None:
            continue
        if row['status']!='excluded' or not row['replay'].startswith('VERIFIED UNSAT '):
            continue
        assert row['accepted_native_states']==len(set(row['ids'])) and (folder/'proofs'/row['proof']).is_file()
        for i in row['ids']:
            result[i]=dict(minimum=row['minimum'],cnf_sha256=row['cnf_sha256'])
    return result


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('allowance',nargs='?',type=int)
    ap.add_argument('--budget',type=float,default=120.0)
    ap.add_argument('--seconds',type=float,default=15.0)
    ap.add_argument('--resume',action='store_true')
    args=ap.parse_args()
    subset,far=partition()
    if args.allowance is None:
        print('343 states classified');return
    start=monotonic()
    exe,source_hash=compiler()
    certified=group_exclusions()
    rows={}
    pending=[]
    dest=HERE/f'both-tips-omit-{args.allowance}.json'
    previous={}
    if args.resume and dest.exists():
        before=json.loads(dest.read_bytes())
        assert before['source_sha256']==source_hash and before['omission_allowance']==args.allowance
        previous={int(i):record for i,record in before['rows'].items() if record['status']=='exhausted'}
    for i,(native,ports,lower) in subset.items():
        if lower>args.allowance:
            rows[i]=dict(status='geometric',lower=lower)
        elif i in certified:
            rows[i]=dict(status='certified',**certified[i])
        elif i in previous:
            rows[i]=previous[i]
        else:
            pending.append(i)
    for i in sorted(pending,key=lambda j:(-subset[j][2],j)):
        native,ports,lower=subset[i]
        remaining=args.budget-(monotonic()-start)
        if remaining<.05:
            rows[i]=dict(status='open')
            continue
        fixed=native|ports
        fields=[i,193,args.allowance,len(fixed),len(far),*sorted(fixed),*sorted(far)]
        packet=(' '.join(map(str,fields))+'\n').encode('ascii')
        try:
            r=subprocess.run([str(exe)],input=packet,capture_output=True,check=True,
                             timeout=min(args.seconds,remaining))
        except subprocess.TimeoutExpired:
            rows[i]=dict(status='open');continue
        j,sets,nodes,conflicts,*path=map(int,r.stdout.split())
        assert i==j
        rec=dict(status='exhausted',retained_subsets=sets,addition_nodes=nodes,degree_branches=conflicts)
        if path:
            check(path)
            assert set(path)&set(range(256))==native and ports<=set(path)
            assert len(path)>=193 and len(far-set(path))<=args.allowance
            rec.update(status='witness',edges=len(path)-1,vertices=path)
            rows[i]=rec
            break
        rows[i]=rec
    counts=Counter(r['status'] for r in rows.values())
    result=dict(seed='records-any',changed_tip_pairs=len(subset),omission_allowance=args.allowance,
                minimum_edges=192,status_counts=counts,source_sha256=source_hash,rows=rows)
    dest.write_text(
        json.dumps(result,separators=(',',':'))+'\n',encoding='utf8',newline='\n')
    print(args.allowance,dict(counts),'sets',sum(r.get('retained_subsets',0) for r in rows.values()),
          'nodes',sum(r.get('addition_nodes',0) for r in rows.values()),flush=True)


if __name__=='__main__':
    main()
