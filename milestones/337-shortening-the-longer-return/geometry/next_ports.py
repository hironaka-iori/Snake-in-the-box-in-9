"""Rebuild the compulsory old-far omissions when moving the long crossing away from 82."""
from collections import Counter
from itertools import combinations,groupby
import json
from audit import HERE,PREVIOUS,R334,read

N=[{v^(1<<j) for j in range(9)} for v in range(512)]
BITS=[sum(1<<w for w in n) for n in N]


def detour(path,ports):
    full=sum(1<<v for v in path)
    far=set(range(256,512))
    best=path
    for i,start in enumerate(path):
        if start<256:
            continue
        removed=0
        for j in range(i+2,min(i+10,len(path))):
            middle,end=path[j-1],path[j]
            if middle<256 or middle in ports or end<256:
                break
            removed|=1<<middle
            occupied=full^removed
            avoid=occupied^((1<<start)|(1<<end))
            room=sum(1<<v for v in far if not (occupied>>v&1) and not BITS[v]&avoid)
            def routes(v,unused,prefix):
                if end in N[v]:
                    yield prefix
                    return
                nxt=BITS[v]&unused
                after=unused&~BITS[v]
                while nxt:
                    bit=nxt&-nxt
                    nxt-=bit
                    u=bit.bit_length()-1
                    yield from routes(u,after,prefix+[u])
            for route in routes(start,room,[]):
                if len(path)-(j-i-1)+len(route)>len(best):
                    best=path[:i+1]+route+path[j:]
    return best


def order(occupied):
    adj={v:N[v]&occupied for v in occupied}
    if any(len(s) not in (1,2) for s in adj.values()):
        return None
    ends=[v for v,s in adj.items() if len(s)==1]
    if len(ends)!=2:
        return None
    seq=[ends[0]]
    while seq[-1]!=ends[1]:
        options=adj[seq[-1]]-set(seq[-2:])
        assert len(options)==1
        seq.append(options.pop())
    return seq if len(seq)==len(occupied) else None


def three_omissions(native,far,ports):
    # No completion retains 338, or both old horizontal neighbours of 344.
    assert 82 in native and 88 in native and N[344]&(native|far)=={88,328,345}
    required={338}
    choices=[frozenset({338,328}),frozenset({338,345})]
    all_drops=set(choices)
    for base in choices:
        for v in far-ports-base:
            all_drops.add(base|{v})
    fresh=set(range(256,512))-far
    results=Counter()
    maxima={}
    best=None
    for dropped in sorted(all_drops,key=lambda s:(len(s),sorted(s))):
        assert required<=dropped and dropped<=far-ports and len(dropped)<=3
        keep=(far-dropped)|native
        word=sum(1<<x for x in keep)
        saturated=sum(1<<v for v in keep if (BITS[v]&word).bit_count()>=2)
        if any((BITS[v]&word).bit_count()>2 for v in keep):
            results['degree']+=1
            continue
        free=[v for v in fresh if not BITS[v]&saturated and (BITS[v]&word).bit_count()<=2]
        need=193-len(keep)
        maxima[len(dropped)]=max(maxima.get(len(dropped),0),len(free))
        assert len(free)<need
        results['cardinality']+=1
        for count in range(max(0,188-len(keep)),len(free)+1):
            for additions in combinations(free,count):
                results['subsets_at_least_187']+=1
                p=order(keep|set(additions))
                if p is not None and (best is None or len(p)>len(best)):
                    best=p
    assert best is not None and ports<=set(best)
    return dict(omission_sets=len(all_drops),bins=dict(results),max_eligible_fresh=maxima,
                maximum_edges=len(best)-1)


def regrow(native,far,ports):
    remaining=native|(far-{338,328})
    component=[min(native)]
    remaining.remove(component[0])
    for v in component:
        added=N[v]&remaining
        remaining-=added
        component.extend(added)
    assert len(component)==184 and len(remaining)==4 and not (native|ports)&remaining
    skeleton=order(set(component))
    assert skeleton and len(skeleton)==184
    best=skeleton
    solutions=0
    def tails(v,occupied,tail):
        yield tail,occupied
        for w in N[v]:
            if w<256 or 1<<w&occupied or (BITS[w]&occupied)!=(1<<v):
                continue
            yield from tails(w,occupied|(1<<w),tail+[w])
    def trims(p):
        for k,v in enumerate(p):
            yield k
            if v<256 or v in ports or k==6:
                return
    for l in trims(skeleton):
        for h in trims(skeleton[::-1]):
            centre=skeleton[l:len(skeleton)-h]
            fixed=sum(1<<v for v in centre)
            for left,occ in tails(centre[0],fixed,[]):
                for right,_ in tails(centre[-1],occ,[]):
                    solutions+=1
                    if len(left)+len(centre)+len(right)>len(best):
                        best=left[::-1]+centre+right
    before=len(best)-1
    gains=[]
    while len(best)<193:
        new=detour(best,ports)
        if len(new)==len(best):
            break
        gains.append(len(new)-len(best))
        best=new
    assert len(set(best))==len(best) and set(v for v in best if v<256)==native
    assert all(((v^best[j]).bit_count()==1)==(j==i+1)
               for i,v in enumerate(best) for j in range(i+1,len(best)))
    runs=[list(g) for _,g in groupby(best,lambda v:v>>8)]
    internal={256+x for r in runs[1:-1] if r[0]<256 for x in (r[0],r[-1])}
    assert ports<=internal
    return best,dict(discarded_four=sorted(remaining),base_path_endpoints=[skeleton[0],skeleton[-1]],
                     tail_regrowths=solutions,after_tail_regrowth=before,far_detour_gains=gains,final_edges=len(best)-1)


def next_construction(native,far,ports,drops,neighbours):
    assert 341 in neighbours
    pending=native|(far-set(drops)-{341})
    component=[min(native)]
    pending.remove(component[0])
    for v in component:
        new=N[v]&pending
        pending-=new
        component.extend(new)
    best=order(set(component))
    assert best and len(best)==len(set(best)) and {v for v in best if v<256}==native
    assert all(((v^best[j]).bit_count()==1)==(j==i+1)
               for i,v in enumerate(best) for j in range(i+1,len(best)))
    runs=[list(g) for _,g in groupby(best,lambda v:v>>8)]
    internal={256+x for r in runs[1:-1] if r[0]<256 for x in (r[0],r[-1])}
    assert ports<=internal
    return best


def main():
    paths=read(PREVIOUS/'paths-34.json.gz')
    ext=read(PREVIOUS/'extensions.json.gz')
    seeds=read(PREVIOUS/'eight-seeds.json')
    outcomes=[]
    witnesses={}
    proposed={}
    for anchor in (26,122):
        pool=[i for i,p in enumerate(paths) if anchor in (p[0],p[-1]) and 82 not in (p[0],p[-1])]
        assert len(pool)==279 and all(82 in paths[i][1:-1] for i in pool)
        parents={}
        for seed in seeds:
            if anchor in seed['tips']:
                parents.setdefault(seed['far_hex'],seed)
        for seed in parents.values():
            archive=read(R334/'near'/seed['source_file'])
            far={v for v in archive['vertices'] if v>=256}
            fixed=set(archive['vertices'])-far-set(archive['long'])
            rows=[]
            for i in pool:
                p=paths[i]
                banned={v+256 for v in p[1:-1]}|{e['forbidden_mirror'] for e in ext[i]['extensions']}
                tips={p[0],p[-1]}
                ports={256+x for x in {*tips,*archive['short_tips']}}
                rows.append(dict(i=i,tips=sorted(tips),drop=sorted(banned&far),add=sorted(ports-far),
                                 native_edits=len(set(p)-set(archive['long'])),extendable=bool(ext[i]['extensions'])))
            cost=lambda r:(len(r['drop']),len(r['add']))
            best=min(map(cost,rows))
            best_row,=[r for r in rows if cost(r)==best]
            assert best==(1,0) and best_row['i']=={26:1673,122:2858}[anchor] and not best_row['extendable']
            assert best_row['drop']==[338]
            i=best_row['i']
            native=fixed|set(paths[i])
            ports={256+x for x in {*best_row['tips'],*archive['short_tips']}}
            assert ports<=far
            repair=three_omissions(native,far,ports)
            path,moves=regrow(native,far,ports)
            if i not in witnesses or len(path)>len(witnesses[i]['vertices']):
                witnesses[i]=dict(vertices=path,edges=len(path)-1,index34=i,source_archive_189=seed['archive'],
                                  pairs=len(path)*(len(path)-1)//2)
            bad={}
            alternate=min((r for r in rows if not r['extendable'] and len(r['drop'])==1 and r['add']),
                          key=lambda r:(r['native_edits'],r['i']))
            d=(far-set(alternate['drop']))|set(alternate['add'])|fixed|set(paths[alternate['i']])
            for v in alternate['add']:
                bad[v]=sorted(vv for vv in N[v]&d if vv>=256)
            other=[]
            for row in rows:
                if row['extendable'] or row['add'] or 88 in row['tips']:
                    continue
                changed,=set(row['tips'])-{anchor}
                neighbours=sorted(N[256+changed]&(far-set(row['drop'])))
                lower=len(row['drop'])+max(0,len(neighbours)-1)
                other.append((lower,len(row['drop']),row['native_edits'],row['i'],row,neighbours))
            degree,drops,edits,j,next_row,neighbours=min(other,key=lambda q:q[:4])
            jp=paths[j]
            if j in (1695,2159):
                next_path=next_construction(fixed|set(jp),far,{256+t for t in (jp[0],jp[-1],*archive['short_tips'])},
                                            next_row['drop'],neighbours)
                if j not in proposed or len(next_path)>len(proposed[j]['vertices']):
                    proposed[j]=dict(vertices=next_path,edges=len(next_path)-1,index34=j,
                                     source_archive_189=seed['archive'],pairs=len(next_path)*(len(next_path)-1)//2)
            outcomes.append(dict(source=seed['archive'],all_same_far_sources=[r['archive'] for r in seeds
                              if r['far_hex']==seed['far_hex']],anchor=anchor,alternatives=len(pool),
                              nonextendable=sum(not r['extendable'] for r in rows),best=best_row,
                              cheapest_native_alternative=alternate,new_crossing_old_neighbours=bad,
                              best_without_88=dict(candidate=next_row,degree_omissions=degree,
                                                  horizontal_contacts_at_new_tip=neighbours),
                              repair=repair,construction=moves))
    related={}
    for i,witness in witnesses.items():
        far={v-256 for v in witness['vertices'] if v>=256}
        pairs=[dict(index34=j,conflicting_mirrors=sorted(256+v for v in far.intersection(p[1:-1])))
               for j,p in enumerate(paths) if (p[0],p[-1])==(paths[i][0],paths[i][-1])]
        assert len(pairs)==7 and all(not ext[x['index34']]['extensions'] for x in pairs)
        related[i]=pairs
    out=dict(scope='Four exact native components, 42 present, 193 absent, 13 short and 34 long, both designated returns internal',
             cases=outcomes,same_tip_alternatives_at_187=related)
    (HERE/'next-ports.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    for i,w in witnesses.items():
        (HERE/f'other-tip-{i}.json').write_text(json.dumps(w,separators=(',',':'))+'\n')
    for i,w in proposed.items():
        (HERE/f'proposed-{i}.json').write_text(json.dumps(w,separators=(',',':'))+'\n')
    print('proposed',[(i,w['edges']) for i,w in proposed.items()])
    for r in outcomes:
        print(r['source'],r['best']['i'],r['repair'],r['construction'])


if __name__=='__main__':
    main()
