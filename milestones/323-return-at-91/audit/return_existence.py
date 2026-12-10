"""Decide whether a return is possible at any length for retained 89--96-edge intervals."""
from collections import deque
import json
from native_sets import HERE, M, N, ordered_components, read, subsets


def bridge(u, v, allowed):
    if u not in allowed or v not in allowed:
        return []
    queue=deque([u])
    prev={u:None}
    while queue:
        site=queue.popleft()
        if site==v:
            path=[]
            while site is not None:
                path.append(site)
                site=prev[site]
            return path[::-1]
        for nxt in sorted(N[site]&allowed):
            if nxt not in prev:
                prev[nxt]=site
                queue.append(nxt)
    return []


def choose(core,holes):
    best=None
    for a in (core,core[::-1]):
        u=a[-1]
        for middle in sorted(holes):
            for v in sorted(holes&N[middle]):
                for y in sorted((holes&N[middle])-{v}):
                    r=[v,middle,y]
                    forbidden=(set(a+r)-{u,v})|N[y]|{y}
                    p=bridge(u,v,set(range(256))-forbidden)
                    if not p:
                        continue
                    path=a+[x+256 for x in p]+r+[y+256]
                    assert len(path)==len(set(path)) and all(
                        ((x^z).bit_count()==1)==(j==i+1)
                        for i,x in enumerate(path) for j,z in enumerate(path) if j>i)
                    candidate=dict(edges=len(path)-1,vertices=path,opposite_bridge=p,returning_component=r)
                    if best is None or candidate['edges'] < best['edges']:
                        best=candidate
                    if best['edges']==len(core)+6:
                        return best
    return best


def shortest(core):
    original=set(core)
    optional={v for v in range(256) if v not in original and
              not N[v]&set(core[1:-1]) and len(N[v]&{core[0],core[-1]})<=1}
    best=None
    geometries=0
    orientations=0
    for extra in subsets(optional):
        parts=ordered_components(original|extra)
        if len(parts)!=2:
            continue
        main,r=sorted(parts,key=len,reverse=True)
        if len(r)<3:
            continue
        geometries+=1
        for a in (main,main[::-1]):
            u=a[-1]
            for ret in (r,r[::-1]):
                v,y=ret[0],ret[-1]
                orientations+=1
                forbidden=(set(a+ret)-{u,v})|N[y]|{y}
                p=bridge(u,v,set(range(256))-forbidden)
                if not p:
                    continue
                path=list(a)+[x+256 for x in p]+list(ret)+[y+256]
                if best is not None and best['edges']<=len(path)-1:
                    continue
                assert len(set(path))==len(path) and all(((x^z).bit_count()==1)==(j==i+1)
                    for i,x in enumerate(path) for j,z in enumerate(path) if j>i)
                best=dict(edges=len(path)-1,vertices=path,opposite_bridge=p,returning_component=list(ret))
    return best,geometries,orientations


def main():
    donors={r['donor_index']:r['path'] for r in read(M/'248-rooted-arm-capacity/parents.json')['rows']
            if r['donor_index'] in (30,49,59,69,73)}
    rows={}
    for size in range(89,97):
        for donor,line,i in ((d,p,j) for d,p in donors.items() for j in range(len(p)-size)):
            a=line[i:i+size+1]
            holes=set(range(256))-set.union(set(a),*(N[v] for v in a))
            edges=sorted((v,w) for v in holes for w in N[v]&holes if v<w)
            degree=max((len(N[v]&holes) for v in holes),default=0)
            case=dict(uncontacted=sorted(holes),uncontacted_edges=edges,max_uncontacted_degree=degree)
            if degree>=2:
                case['witness']=choose(a,holes)
                assert case['witness'] is not None
                # Length size+7 forces the main component to equal the window
                # and the returned component to have two edges. choose() tries
                # all such orientations, so a size+8 witness is also minimal.
                assert case['witness']['edges'] in (size+7,size+8)
                case['shortest_edges']=case['witness']['edges']
            if size==91:
                best,ng,no=shortest(a)
                assert bool(best)==('witness' in case)
                case.update(native_geometries=ng,orientations=no)
                if best:
                    case['witness']=best
                    case['shortest_edges']=best['edges']
            rows[f'{donor}-{i}-{size}']=case
    (HERE/'return-existence.json').write_text(json.dumps(rows,separators=(',',':'))+'\n',
                                             encoding='utf8',newline='\n')
    print('possible by size', {k:sum('witness' in r for w,r in rows.items()
          if w.endswith('-'+str(k))) for k in range(89,97)})


if __name__=='__main__':
    main()
