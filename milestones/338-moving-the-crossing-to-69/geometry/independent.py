"""Check the distance-constrained formula dimensions, parent changes and additional orders."""
import json
from hashlib import sha256
from verify import HERE,ROUND,M,read,native,verify_path,certificate,dimensions
from coverage_formulas import totalizer
from change import catalogue


def main():
    states,groups,paths=native()
    others=catalogue()
    assert len(others)==526 and states.keys().isdisjoint(others)
    rows=states|others
    lookup={frozenset(r['native']):i for i,r in rows.items()}
    assert len(lookup)==len(rows)
    records=[]
    for file in sorted(HERE.glob('bridged-*.json'))+sorted(HERE.glob('near-*.json')):
        w=verify_path(file,rows,lookup)
        w.pop('far')
        records.append(w)
    parents={}
    for i,source in ((1695,245),(2159,1227)):
        p=read(M/f'334-rebuilding-all-long-returns/near/witness-189-13-34-archive-{source}.json')['vertices']
        assert len(set(p))==len(p)==190
        assert all(((u^p[k]).bit_count()==1)==(k==j+1)
                   for j,u in enumerate(p) for k in range(j+1,len(p)))
        parents[source]={v for v in p if v>=256}
        assert len(parents[source])==91
    folder=ROUND/'distance'
    report=[]
    packed=read(folder/'compact.json')
    for d in read(folder/'results.json'):
        i,=d['ids']
        assert (i,d['parent']) in ((1695,245),(2159,1227))
        assert d['extensions']==[42] and not d['square_residual'] and d['maximum_archive_far_omissions'] is None
        f=parents[d['parent']]
        row=states[i]
        lost={v for v in f if v-256 not in row['far']}
        assert d['unavailable']==sorted(lost)
        extra_vars,extra_clauses=totalizer(91-len(lost),d['limit']-len(lost))
        base=dict(d,variables=d['variables']-extra_vars,clauses=d['clauses']-extra_clauses)
        dimensions([row],d['minimum'],base)
        out=dict(index=i,limit=d['limit'],minimum=d['minimum'],extra_variables=extra_vars,
                 extra_clauses=extra_clauses,status=d['status'],formula=d['cnf_sha256'])
        if d['status']=='witness':
            file=folder/d['file']
            w=verify_path(file,states,lookup,i)
            assert file.read_bytes()==(ROUND/file.name).read_bytes()
            far=w.pop('far')
            assert sorted(f-far)==d['omitted'] and sorted(far-f)==d['inserted']
            assert len(f-far)<=d['limit'] and w['edges']>=d['minimum']
            out.update(w,omissions=len(f-far),insertions=len(far-f))
        elif d['status']=='excluded':
            certificate(d,folder,packed)
            proof=packed[d['proof']]
            out['proof_sha256']=sha256((folder/'certificates'/proof['file']).read_bytes()).hexdigest()
            assert out['proof_sha256']==proof['sha256']
        report.append(out)
    out=dict(distance=report,other_orders=records,other_pairs=sum(w['checked_pairs'] for w in records))
    (HERE/'independent.json').write_text(json.dumps(out,indent=1)+'\n')
    print('additional orders',len(records),out['other_pairs'],'pairs')
    print([(d['index'],d['limit'],d['minimum'],d['status'],d.get('edges')) for d in report])


if __name__=='__main__':
    main()
