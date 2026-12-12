"""Extend each 34-edge return at either tip and place it on known opposite occupations."""
from collections import Counter,defaultdict
from hashlib import sha256
from itertools import combinations,groupby
from census34 import HERE,M,PRIOR,read,save,mask,vertices,N
import json


def pair(a,b):return tuple(sorted((a,b)))


def checked(p):
    assert len(p)==len(set(p)) and all(isinstance(v,int) and 0<=v<512 for v in p)
    assert all(((u^p[i]).bit_count()==1)==(j==i+1) for j,u in enumerate(p) for i in range(j))


def path(sites):
    graph={v:[v^1<<b for b in range(9) if v^1<<b in sites] for v in sites}
    ends=sorted(v for v in sites if len(graph[v])==1)
    if len(ends)!=2 or any(len(g) not in (1,2) for g in graph.values()):return None
    q=[ends[0]]
    while q[-1]!=ends[1]:
        q.append(next(v for v in graph[q[-1]] if len(q)==1 or v!=q[-2]))
    return q if len(q)==len(sites) else None


def opposite_sources():
    shortdir=M/'334-rebuilding-all-long-returns/near'
    source=M/'332-escaping-the-native-exchange-component/archive'
    base=read(source/'far-alignments.json.gz')
    F={int(r['far_hex'],16):[f'R332 occupation {i}'] for i,r in enumerate(base)}
    for bank in ['191','190','189','189-extra','188']:
        data=read(shortdir/f'bank-{bank}.json.gz')['exact_two_returns']
        for key,cases in data.items():
            for r in cases:
                f=mask(v-256 for v in r['vertices'] if v>=256)
                F.setdefault(f,[]).append(f'{bank}/{r["archive_index"]}/{key}')
    return F


def main():
    Q=read(HERE/'paths-34.json.gz')
    G=read(PRIOR/'census.json');region=mask(G['regions'][1]['sites']);a,b=G['fixed'];a=[42]+a
    short,=read(PRIOR/'maximum-18.json.gz');long=read(PRIOR/'maximum-59.json.gz')
    long_masks={mask(p):i for i,p in enumerate(long)}
    F=opposite_sources()
    pairs=defaultdict(list);rows=[]
    for i,p in enumerate(Q):
        S=mask(p);ext=[]
        for tip in (p[0],p[-1]):
            for u in vertices(N[tip]&region&~S):
                if N[u]&S!=1<<tip:continue
                ext.append(dict(tip=tip,new_tip=u,forbidden_mirror=256+u,long35=long_masks[S|(1<<u)]))
        rows.append(dict(id=i,tips=list(pair(p[0],p[-1])),extensions=ext))
        pairs[pair(p[0],p[-1])].append(i)
    assert sum(len(r['extensions']) for r in rows)==2*len(long)
    save(HERE/'extensions.json.gz',rows)
    higher=defaultdict(list)
    for i,l in enumerate(long):
        for changed,held in [(l[0],l[-1]),(l[-1],l[0])]:
            for old in vertices(N[changed]&region):
                if old!=held and pair(old,held) in pairs:
                    higher[pair(old,held)].append((old,changed,held,i))
    # A tip square can use a completely different 35-edge interior.
    save(HERE/'tip-transfers.json.gz',
         [{'tips':list(t),'native34':ids,'replacements35':higher[t]} for t,ids in sorted(pairs.items())])
    fixed_sites=set(a+b+short); dead=mask(a[1:-1]+b[1:-1]+short[1:-1])
    tips=mask([short[0],short[-1]])
    hits=[]; models={}; newPaths={}
    for f,labels in F.items():
        if f&dead or tips&~f:continue
        if f.bit_count()+99<189:continue
        endpoints={x for x in vertices(f) if (N[x]&f).bit_count()<2}
        if not {short[0],short[-1]}<=endpoints:continue
        fixed_tips=[{p[0],p[-1]}&set(vertices(f)) for p in (a,b)]
        if not all(fixed_tips) or not all(q<=endpoints for q in fixed_tips):continue
        for t in combinations(sorted(endpoints&set(G['regions'][1]['sites'])),2):
            if t not in pairs:continue
            candidates=[i for i in pairs[t] if not f&mask(Q[i][1:-1])]
            if not candidates:continue
            # All candidates for this F have the same two crossing edges.
            # Connectivity and degrees outside the chosen native path agree.
            far={v+256 for v in vertices(f)}
            base_path=path(fixed_sites|set(Q[candidates[0]])|far)
            if not base_path:continue
            for i in candidates:
                p=path(fixed_sites|set(Q[i])|far)
                assert p is not None
                g=[list(r) for _,r in groupby(p,lambda u:u>>8)]
                assert {frozenset(short),frozenset(Q[i])}<={frozenset(r) for r in g[1:-1]}
                checked(p)
                record=dict(long34=i,tips=list(t),edges=len(p)-1,source=labels[0],
                            far_hex=format(f,'x'),extendable=bool(rows[i]['extensions']))
                h=sha256(','.join(map(str,p)).encode()).hexdigest()[:12]
                record['witness']=h
                newPaths[h]=p
                hits.append(record)
            models.setdefault(format(f,'x'),labels)
    save(HERE/'placements.json.gz',hits)
    save(HERE/'witnesses.json.gz',dict(sorted(newPaths.items())))
    summary=dict(known_length34=len(Q),distinct_tip_pairs=len(pairs),distinct_far=len(F),
           extension_count_hist=Counter(len(r['extensions']) for r in rows),
           extendable_at_both=sum(len({e['tip'] for e in r['extensions']})==2 for r in rows),
           eligible_tip_pair_sizes={f'{u},{v}':len(ids) for (u,v),ids in pairs.items()},
           realised_edges=Counter(r['edges'] for r in hits),
           realised_tips={f'{u},{v}':Counter(r['edges'] for r in hits if r['tips']==[u,v])
                          for u,v in sorted({tuple(r['tips']) for r in hits})})
    (HERE/'placements-summary.json').write_text(json.dumps(summary,indent=1)+'\n')
    print('lengths',summary['realised_edges'],'tips',summary['realised_tips'],len(models),len(newPaths))


if __name__=='__main__':main()
