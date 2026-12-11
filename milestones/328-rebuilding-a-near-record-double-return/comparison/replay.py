"""Replay the explicit changes of native sites, ports and complete snakes."""
from itertools import groupby
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
M = HERE.parents[1]


def checked(p, n):
    assert len(p) == len(set(p)) and all(0 <= v < 1<<n for v in p)
    assert all(((p[j]^u).bit_count()==1) == (j==i+1)
               for i,u in enumerate(p) for j in range(i+1,len(p)))


def moves(native, run):
    """Replace an internal vertex, reverse the section through the old tip."""
    for oriented in (run,run[::-1]):
        t=oriented[-1]
        for i in range(1,len(run)-2):
            a,c,b=oriented[i-1:i+2]
            for j in range(8):
                x=a^(1<<j)
                if x in native:
                    continue
                neighbours={y for y in native-{c} if (x^y).bit_count()==1}
                if neighbours=={a,t}:
                    yield dict(remove=c,insert=x,old_port=t,new_port=b,old_run=oriented,
                               new_run=oriented[:i]+[x]+oriented[:i:-1])


def main():
    data=json.loads((M/'248-rooted-arm-capacity/parents.json').read_bytes())
    donors={r['donor_index']:r['path'] for r in data['rows']}
    rows=json.loads((HERE/'constructions.json').read_bytes())['constructions']
    checks={}
    for name,r in rows.items():
        source=donors[r['donor']]
        old,new=r['before'],r['after']
        checked(old,8)
        checked(new,8)
        assert new==donors[20]
        mapping=r['axis_images']
        assert sorted(mapping)==list(range(8))
        assert old==[r['translation']^sum(((v>>i)&1)<<a for i,a in enumerate(mapping)) for v in source]
        bit=1<<r['axis']
        native=lambda v: bool(v&bit)==bool(r['side'])
        marked=[]
        for path,when in ((old,'old'),(new,'new')):
            runs=[list(g) for _,g in groupby(path,native)]
            assert [len(q)-1 for q in runs]==r[when+'_run_edges']
            for i,o in enumerate(r['retained']):
                k=o[when]
                q=runs[k]
                w=o['vertices']
                assert native(q[0]) and (i==0 or 0<k<len(runs)-1)
                assert any(q[j:j+len(w)] in (w,w[::-1]) for j in range(len(q)-len(w)+1))
            assert len({o[when] for o in r['retained']})==3
            marked.append({v for v in path if native(v) and v^bit in set(path)})
        oldset,newset=set(old),set(new)
        for expected,got in ((oldset-newset,r['omitted']),(newset-oldset,r['added']),
                ({v for v in oldset-newset if native(v)},r['lost_native']),
                ({v for v in newset-oldset if native(v)},r['gained_native']),
                (marked[0]-marked[1],r['lost_ports']),(marked[1]-marked[0],r['gained_ports'])):
            assert expected==set(got)
        checks[name]=dict(source_pairs=len(old)*(len(old)-1)//2,target_pairs=len(new)*(len(new)-1)//2,
                          opposite_removed=sorted(set(r['omitted'])-set(r['lost_native'])),
                          opposite_added=sorted(set(r['added'])-set(r['gained_native'])))
    r=rows['fewest-native-edits']
    old,new=r['before'],r['after']
    nset={x for x in old if x&64}
    a=[list(g) for _,g in groupby(old,lambda v:v&64)][3]
    b=[list(g) for _,g in groupby(new,lambda v:v&64)][3]
    mv,=[x for x in moves(nset,a) if x['new_run'] in (b,b[::-1])]
    assert (mv['remove'],mv['insert'],mv['old_port'],mv['new_port']) == (121,253,245,113)
    evidence=dict(verification=checks,donor_17_native_move=mv)
    archive=json.loads((M/'327-releasing-a-tip-for-two-returns/nearby/matches.json').read_bytes())
    p=archive['near190']['maxima']['any']['ordered_vertices']
    checked(p,9)
    runs=[list(g) for _,g in groupby(p,lambda x:x>>8)]
    selected={v for v in p if v<256}
    cases=[]
    for k in (1,5):
        for m in moves(selected,runs[k]):
            newset=selected-{m['remove']}|{m['insert']}
            newruns=[(m['new_run'] if j==k else s) for j,s in enumerate(runs) if s[0]<256]
            induced_edges={tuple(sorted((v,w))) for v in newset for w in newset
                           if v<w and (v^w).bit_count()==1}
            run_edges={tuple(sorted((v,w))) for q in newruns for v,w in zip(q,q[1:])}
            assert len(newset)==len(selected) and induced_edges==run_edges
            assert m['old_port']+256 in p and m['new_port']+256 not in p and m['insert']+256 not in p
            oldports={v for v in selected if v+256 in p}
            ports=oldports-{m['old_port']}|{m['new_port']}
            cases.append(dict(marked_source_run=k,native_runs=newruns,crossing_sites=sorted(ports),**m))
    evidence['near190_native_choices']=cases
    (HERE/'replay.json').write_text(json.dumps(evidence,separators=(',',':'))+'\n',encoding='ascii')
    print(len(rows),'eight-dimensional witness records;',len(cases),'nine-dimensional native choices')


if __name__=='__main__':
    main()
