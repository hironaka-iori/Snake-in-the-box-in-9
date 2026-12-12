"""Compare archived 189-edge occupations, check the orders and rank same-tip alternatives."""
from itertools import groupby
import json
import sys
from placements import HERE,M,PRIOR,read,save,checked,mask

SOURCE=M/'334-rebuilding-all-long-returns/near'
sys.path.insert(0,str(SOURCE))
from repair import solve


def main():
    paths=read(HERE/'paths-34.json.gz')
    index={frozenset(p):i for i,p in enumerate(paths)}
    catalogue=read(HERE/'extensions.json.gz')
    arms=read(PRIOR/'census.json')['fixed']
    A,B=frozenset([42]+arms[0]),frozenset(arms[1])
    short,=read(PRIOR/'maximum-18.json.gz')
    result=[]; ranked=[]; scopes=[];seen=set()
    for file in sorted(SOURCE.glob('witness-189-13-34-archive-*.json')):
        seed=read(file);p=seed['vertices'];checked(p)
        assert len(p)==190
        runs=[list(g) for _,g in groupby(p,lambda v:v>>8)]
        assert runs==seed['horizontal_runs']
        key=frozenset(seed['long']);i=index[key]
        near={v for v in p if v<256};far=set(p)-near
        native={frozenset(r) for r in runs if r[0]<256}
        assert native=={A,B,key,frozenset(short)}
        assert {key,frozenset(short)}<={frozenset(r) for r in runs[1:-1]}
        far_hex=format(mask(v-256 for v in far),'x')
        tips=catalogue[i]['tips'];ext=catalogue[i]['extensions']
        assert {e['forbidden_mirror'] for e in ext}.isdisjoint(far)
        result.append(dict(archive=seed['archive_index'],index34=i,tips=tips,source_file=file.name,
                           edges=189,pair_comparisons=len(p)*(len(p)-1)//2,
                           near_sites=len(near),far_sites=len(far),endpoints=[p[0],p[-1]],far_hex=far_hex,
                           runs=[dict(facet=r[0]>>8,edges=len(r)-1,first=r[0],last=r[-1]) for r in runs],
                           to_35=ext))
        if far_hex in seen:continue
        seen.add(far_hex)
        cases=[c for c in catalogue if c['tips']==tips]
        for c in cases:
            j=c['id'];q=paths[j]
            new_near=(near-key)|set(q)
            compulsory=far&{v+256 for v in q[1:-1]}
            banned=far&{e['forbidden_mirror'] for e in c['extensions']}
            ranked.append(dict(source=seed['archive_index'],index34=j,forbidden_by_interior=sorted(compulsory),
                         forbidden_at_192_by_334=sorted(banned),extendable=bool(c['extensions']),
                         native_sites_to_replace=len(set(q)-key)))
            ports={v+256 for v in (*tips,short[0],short[-1])}
            # From this dense seed a completion with <=2 omissions already has >=187 edges.
            # For the proposed nonextendable alternatives also inspect every smaller length.
            target=(0 if len(compulsory)==1 and not c['extensions'] else 192)
            orders,metrics=solve(new_near,ports,far,2,target)
            assert not orders
            scopes.append(dict(source=seed['archive_index'],index34=j,omissions_at_most=2,
                         target_edges=target,**metrics,solutions=0))
    (HERE/'eight-seeds.json').write_text(json.dumps(sorted(result,key=lambda r:r['archive']),indent=1)+'\n')
    save(HERE/'same-tips.json.gz',ranked)
    save(HERE/'two-omissions.json.gz',scopes)
    print('totals',len(result),len(ranked),len(scopes),sum(r['trials'] for r in scopes),
          sum(r['candidate_subsets'] for r in scopes),sum(r['target_edges']==0 for r in scopes))


if __name__=='__main__':main()
