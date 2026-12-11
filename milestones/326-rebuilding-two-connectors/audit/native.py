"""Classify the complete donor-facet occupations, crossings and orders."""
from collections import Counter, deque
from itertools import permutations, product
import gzip
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
M = HERE.parents[1]
N = [{v ^ (1 << k) for k in range(8)} for v in range(256)]
ALL = set(range(256))


def read(path):
    return json.loads(path.read_bytes())


def donor():
    rows = read(M / '248-rooted-arm-capacity/parents.json')['rows']
    return next(r['path'][:90] for r in rows if r['donor_index'] == 59)


def components(sites):
    if any(len(N[v] & sites) > 2 for v in sites):
        return []
    pending = set(sites)
    paths = []
    for v in sorted(sites):
        if v not in pending or len(N[v] & sites) > 1:
            continue
        p = []
        while True:
            p.append(v)
            pending.remove(v)
            nxt = N[v] & pending
            if not nxt:
                break
            v, = nxt
        paths.append(p)
    return [] if pending else sorted(paths, key=lambda p: (-len(p),p))


def masks():
    core = donor()
    middle = set(core[1:-1])
    extras = sorted(v for v in ALL - set(core) if N[v].isdisjoint(middle))
    result = []
    for mask in range(1 << len(extras)):
        sites = set(core) | {v for k,v in enumerate(extras) if mask >> k & 1}
        runs = components(sites)
        if sum(len(p) >= 3 for p in runs[1:]) >= 2:
            result.append(runs)
    return extras, result


def orders(runs):
    n = len(runs)
    for order in permutations(range(n)):
        if order[0] > order[-1]:
            continue
        if any(len(runs[i]) < 3 for i in order[1:-1]):
            continue
        for reverse in product(*[(False,True) if len(runs[i])>1 else (False,) for i in order]):
            parts = [runs[i][::-1] if rev else runs[i] for i,rev in zip(order,reverse)]
            choices = []
            for i in (order[0],order[-1]):
                if i == 0:
                    choices.append((False,True))
                else:
                    choices.append((len(runs[i]) >= 3,))
            for left,right in product(*choices):
                yield parts,left,right


def ball(sites):
    return sites.union(*(N[v] for v in sites))


def bridge(a,b,free,shift):
    if a not in free or b not in free:
        return None
    parent = {a:None}
    queue = deque([a])
    while queue:
        v = queue.popleft()
        if v == b:
            p = [v]
            while parent[v] is not None:
                v = parent[v]
                p.append(v)
            return p[::-1]
        for d in range(8):
            w = v ^ (1 << ((shift+d)%8))
            if w in free and w not in parent:
                queue.append(w)
                parent[w] = v
    return None


def realise(parts,left,right):
    fixed = set().union(*parts)
    ports = [(p[-1],q[0]) for p,q in zip(parts,parts[1:])]
    stubs = set(([parts[0][0]] if left else []) + ([parts[-1][-1]] if right else []))
    roots = set().union(stubs,*ports)
    assert len(roots) == 2*len(ports)+len(stubs)
    domains = [(ALL - fixed | {a,b}) - ball(roots-{a,b}) for a,b in ports]
    if any(not bridge(a,b,free,0) for (a,b),free in zip(ports,domains)):
        return 'port separation',None
    for shift in range(8):
        for order in permutations(range(len(ports))):
            blocked = set()
            chosen = {}
            for i in order:
                p = bridge(*ports[i],domains[i]-blocked,shift)
                if not p:
                    break
                chosen[i] = p
                blocked.update(ball(set(p)))
            if len(chosen) == len(ports):
                path = [parts[0][0]+256] if left else []
                for i,p in enumerate(parts):
                    path.extend(p)
                    if i in chosen:
                        path.extend(v+256 for v in chosen[i])
                if right:
                    path.append(parts[-1][-1]+256)
                assert len(path) == len(set(path))
                assert all(((path[i]^path[j]).bit_count()==1) == (j==i+1)
                           for j in range(len(path)) for i in range(j))
                return 'realised',chosen
    return 'unresolved',None


def main():
    extras,cases = masks()
    results=[]
    records=[]
    for parts in cases:
        counts=Counter()
        crossing=Counter()
        for runs,left,right in orders(parts):
            status,connectors=realise(runs,left,right)
            counts[status]+=1
            cross=2*(len(parts)-1)+int(left)+int(right)
            crossing[(cross,status)]+=1
            records.append(dict(mask=len(results),ordered_native_ends=[(p[0],p[-1]) for p in runs],
                                opposite_start=left,opposite_finish=right,crossings=cross,
                                status=status,opposite_connectors=connectors))
        results.append(dict(native_ends=[(p[0],p[-1]) for p in parts],extra_components=parts[1:],
                            counts=counts,by_crossings={str(k):{s:c for (n,s),c in crossing.items() if n==k}
                            for k in sorted({n for n,s in crossing})}))
    summary=dict(donor=59,offset=0,edges=89,candidate_extra_sites=extras,
                 subsets_examined=1<<len(extras),cases=results)
    (HERE/'native.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='utf8',newline='\n')
    data=(json.dumps(records,separators=(',',':'))+'\n').encode()
    (HERE/'orders.json.gz').write_bytes(gzip.compress(data,mtime=0))
    for r in results:
        print(r['extra_components'],r['counts'],r['by_crossings'])


if __name__=='__main__':
    main()
