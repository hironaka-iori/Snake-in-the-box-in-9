"""Project the alternative native interiors onto each partner of 69."""
from collections import Counter
import json
import gzip
from verify import HERE,R331,PREVIOUS,read,native,ADJ
from transversals import ALL,family,minimal_transversals,verts


def reflect(v):
    return (v&~96)|((1-(v>>5&1))<<6)|((1-(v>>6&1))<<5)


def catalogue(rows,groups,forbidden):
    output=[]
    for other,ids in sorted(groups.items()):
        labels=[]
        for i in ids:
            sites=rows[i]['far']-forbidden[i]
            labels.append(dict(U=sum(1<<v for v in sites)))
        possible,common,blocks,cuts=family(labels)
        # Remove dominated alternatives only for the double duality check.
        reduced={s for s in blocks if not any(b!=s and s&b==b for b in blocks)}
        assert set(minimal_transversals(cuts))==reduced
        assert all(all(s&b for b in blocks) for s in cuts)
        output.append(dict(partner=other,ids=ids,prohibited=list(verts(ALL^possible)),
                      extra_restrictions=[list(verts(s)) for s in cuts],
                      compatible_ids_for_each_auxiliary_site={v:[i for i,l in zip(ids,labels) if l['U']>>v&1]
                                                             for v in verts(possible^common)}))
    return output


def main():
    rows,groups,paths=native()
    all_long=read(R331/'maximum-59.json.gz')
    indices={frozenset(p):i for i,p in enumerate(all_long)}
    mate=read(PREVIOUS/'reflected-34.json.gz')['mates']
    extensions=read(PREVIOUS/'extensions.json.gz')
    placements=[]
    forbidden={}
    for i,state in rows.items():
        p=paths[i]
        j=mate[i]
        assert i!=j and j in rows and i==mate[j]
        assert list(map(reflect,p)) in (paths[j],paths[j][::-1])
        found=[]
        for t,path in ((p[0],p[::-1]),(p[-1],p)):
            for u in ADJ[t]:
                if u in state['native'] or set(ADJ[u])&state['native']!={t}:
                    continue
                k=indices[frozenset(path+[u])]
                assert path+[u] in (all_long[k],all_long[k][::-1])
                found.append(dict(tip=t,new_tip=u,forbidden_mirror=u+256,long35=k))
        found.sort(key=lambda opt:opt['new_tip'])
        assert found==sorted(extensions[i]['extensions'],key=lambda opt:opt['new_tip'])
        forbidden[i]={e['new_tip'] for e in found}
        placements.append(dict(id=i,partner=p[0]^p[-1]^69,reflected=j,extensions=found))
    assert all(set(map(reflect,fs))==forbidden[mate[i]] for i,fs in forbidden.items())
    base=catalogue(rows,groups,{i:set() for i in rows})
    full=catalogue(rows,groups,forbidden)
    output=dict(placements=placements,sets_at_all_lengths=base,sets_at_192=full)
    raw=(json.dumps(output,separators=(',',':'))+'\n').encode()
    (HERE/'masks.json.gz').write_bytes(gzip.compress(raw,mtime=0))
    print('Extension counts',Counter(len(v) for v in forbidden.values()))
    print('By tip',Counter(e['tip'] for p in placements for e in p['extensions']))
    for banks in (base,full):
        print(Counter(len(c) for b in banks for c in b['extra_restrictions']))
        print('Maximal arity',Counter(max((len(c) for c in b['extra_restrictions']),default=0) for b in banks))
        print('26/122',[(b['partner'],len(b['extra_restrictions'])) for b in banks if b['partner'] in (26,122)])


if __name__=='__main__':
    main()
