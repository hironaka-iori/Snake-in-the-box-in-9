"""Replace one native return site, retaining the full support of every other run."""
from collections import Counter
from itertools import groupby, product
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
M = HERE.parents[1]
INPUT = M/'327-releasing-a-tip-for-two-returns/nearby/matches.json'
CONTROL = M/'328-rebuilding-a-near-record-double-return/comparison/constructions.json'


def facets(path,axis):
    return [list(g) for _,g in groupby(path,lambda v:bool(v & 1<<axis))]


def checked(seq):
    assert len(seq)==len(set(seq))
    assert all(((a^seq[j]).bit_count()==1)==(j==i+1)
               for i,a in enumerate(seq) for j in range(i+1,len(seq)))


def walk(sites, near):
    adj = {v:sites & near[v] for v in sites}
    if any(len(n)>2 or not n for n in adj.values()):
        return None
    tips = sorted(v for v,n in adj.items() if len(n)==1)
    if len(tips)!=2:
        return None
    p = [tips[0]]
    while True:
        ns = adj[p[-1]].difference(p[-2:])
        if not ns:
            return p if len(p)==len(sites) else None
        p.append(next(iter(ns)))


def oriented(new, old):
    if old[0] in (new[0],new[-1]):
        return new if new[0]==old[0] else new[::-1]
    if old[-1] in (new[0],new[-1]):
        return new if new[-1]==old[-1] else new[::-1]
    source_edges = set(zip(old,old[1:]))
    return max((new,new[::-1]), key=lambda p:(len(source_edges.intersection(zip(p,p[1:]))),p))


def replacements(path, marked, others, axis, dimension):
    checked(path)
    runs = facets(path,axis)
    side = runs[marked][0] & 1<<axis
    face = {v for v in range(1<<dimension) if v & 1<<axis == side}
    native_indices = [i for i,r in enumerate(runs) if r[0] in face]
    native = {v for r in runs if r[0] in face for v in r}
    opposite = set(path)-native
    near = {v:{v^1<<j for j in range(dimension) if j!=axis} for v in face}
    assert len(others)>=2 and all(i in native_indices and i!=marked and 0<i<len(runs)-1 for i in others)
    out = []
    for i in others:
        old = runs[i]
        tips = {old[0],old[-1]}
        available = {v for v in face-native if near[v].isdisjoint(native-set(old))}
        for j,u in enumerate(old):
            unchanged = set(old)-{u}
            if j in (0,len(old)-1):
                fragment = old[1:] if j==0 else old[:-1]
                candidates = near[fragment[0]] | near[fragment[-1]]
            else:
                candidates = set().union(*(near[a] & near[b]
                    for a,b in product({old[0],old[j-1]},{old[j+1],old[-1]})))
            by_fragments = set()
            for v in sorted(available & candidates):
                p = walk(unchanged|{v},near)
                if p is None or {p[0],p[-1]}==tips:
                    continue
                by_fragments.add(v)
                p = oriented(p,old)
                newtips = [p[0],p[-1]]
                shared = len(tips.intersection(newtips))
                kind = (('tip substitution' if shared else 'end shift') if u in tips else
                        ('one fragment reversed' if shared else 'both ports moved after interior deletion'))
                far_ports = [t^(1<<axis) for t in newtips]
                forbidden_mirrors = {t^(1<<axis) for t in p[1:-1]}
                out.append(dict(run_index=i,removed=u,added=v,replacement=p,
                                old_ports=[old[0],old[-1]],new_ports=newtips,
                                far_ports=far_ports,kind=kind,
                                forced_far_additions=sorted(set(far_ports)-opposite),
                                forced_far_deletions=sorted(opposite & forbidden_mirrors)))
            # Independent support scan. Only degrees contributed by the new site can change.
            brute = set()
            endpoints = {x for x in unchanged if len(near[x]&unchanged)<=1}
            for v in available:
                contacts = near[v]&unchanged
                if not contacts or not contacts<=endpoints or len(contacts)>2:
                    continue
                expected = 1 if u in tips else 2
                if len(contacts)!=expected:
                    continue
                if u not in tips and not (contacts&set(old[:j]) and contacts&set(old[j+1:])):
                    continue
                new_ends = {x for x in unchanged if len(near[x]&unchanged)+int(x in contacts)==1}
                if len(contacts)==1:
                    new_ends.add(v)
                if new_ends!=tips:
                    brute.add(v)
            assert by_fragments==brute
    return native_indices, out


def main():
    bank=json.loads(INPUT.read_bytes())
    donors=json.loads((M/'248-rooted-arm-capacity/parents.json').read_bytes())['rows']
    donor=next(r['path'] for r in donors if r['donor_index']==59)
    output={}
    for group in ('near190','records'):
        for name,row in bank[group]['maxima'].items():
            path=row['ordered_vertices']
            at, start, n = row['path_offset'], row['donor_offset'], row['edges']
            assert path[at:at+n+1] == donor[start:start+n+1]
            indices,moves=replacements(path,row['marked_run'],row['other_nonterminal_native_runs'],8,9)
            key=group+'-'+name
            output[key]=dict(source_group=group,source_index=row['source_index'],source_axis=row['source_axis'],
                source_reversed=row['reversed'],ordered_vertices=path,marked_run=row['marked_run'],
                native_run_indices=indices,donor_offset=row['donor_offset'],path_offset=row['path_offset'],
                donor_edges=row['edges'],moves=moves)
            print(key,len(moves),dict(Counter(r['kind'] for r in moves)),flush=True)
    (HERE/'catalogue.json').write_text(json.dumps(output,separators=(',',':'))+'\n',encoding='utf-8',newline='\n')
    row=json.loads(CONTROL.read_bytes())['constructions']['fewest-native-edits']
    marked,*others=[m['old'] for m in row['retained']]
    _,moves=replacements(row['before'],marked,others,row['axis'],8)
    matched=[x for x in moves if [x['removed']]==row['lost_native'] and [x['added']]==row['gained_native']]
    assert len(matched)==1
    move=matched[0]
    after=facets(row['after'],row['axis'])
    mapped=next(m['new'] for m in row['retained'] if m['old']==move['run_index'])
    assert move['replacement'] in (after[mapped],after[mapped][::-1])
    (HERE/'eight-cube-control.json').write_text(json.dumps(dict(source='fewest-native-edits',
        dimension=8,axis=row['axis'],side=row['side'],move=move,before=row['before'],after=row['after']),
        separators=(',',':'))+'\n',encoding='utf-8',newline='\n')


if __name__=='__main__':
    main()
