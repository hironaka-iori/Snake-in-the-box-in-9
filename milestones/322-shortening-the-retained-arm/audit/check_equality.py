"""Rebuild the 191-edge fixed-native instances and independently locate archive placements."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
from check_windows import HERE, M, W, N, previous, certificate, cycle_cut, degree, is_path, read


def steps(p):
    return [x^y for x,y in zip(p,p[1:])]


def norm(steps):
    order={}
    return tuple(order.setdefault(x,len(order)) for x in steps)


def placements(core,bank):
    target=steps(core)
    normed=norm(target)
    axes=list(dict.fromkeys(target))
    assert len(axes)==8
    allaxes={1<<j for j in range(9)}
    axes.extend(allaxes-set(axes))
    out={}
    names={}
    for id,p in enumerate(bank):
        for f,q in enumerate((p,p[::-1])):
            word=steps(q)
            for start in range(len(p)-len(core)+1):
                patch=word[start:start+len(target)]
                if norm(patch)!=normed:
                    continue
                origin=list(dict.fromkeys(patch))
                origin.extend(allaxes-set(origin))
                image={v:core[0]^sum(b for a,b in zip(origin,axes) if (v^q[start])&a) for v in q}
                path=[image[v] for v in q]
                assert path[start:start+len(core)]==core and is_path(path)
                sites=tuple(sorted(path))
                out[sites]=min(start,len(p)-len(core)-start)
                names[id,f,start]=sites
    return out,names


def formula(core,both,mapped,cycles):
    f=previous.Formula()
    ends={core[0],core[-1]}
    fixed=set(core)
    sites={v:f.variable() for v in range(256) if v not in fixed-ends}
    if both:
        f.clauses.extend([[sites[v]] for v in sorted(ends)])
    else:
        f.clauses.append([sites[v] for v in sorted(ends)])
    tips={v:f.variable() for v in sites}
    for colour in (0,1):
        required=96-sum(v.bit_count()%2==colour for v in fixed)
        f.exactly([x for v,x in sites.items() if (v+256).bit_count()%2==colour],required)
        candidates=[t for v,t in tips.items() if (v+256).bit_count()%2==colour]
        if not both:
            candidates += [-sites[v] for v in sorted(ends) if v.bit_count()%2==colour]
        f.exactly(candidates,1)
    for v,x in sites.items():
        degree(f,x,tips[v],[sites[u] for u in N[v][:8] if u in sites],int(v in ends))
    previous.face_constraints(f,sites,fixed)
    far={256+v:x for v,x in sites.items()}
    for ring in cycles:
        cycle_cut(f,far,fixed,ring)
    allowed=fixed|far.keys()
    for p in sorted(mapped):
        if set(p)<=allowed:
            f.clauses.append([-far[v] for v in p if v in far])
    return f


def main():
    donors={d['donor_index']:d['path'] for d in read(M/'248-rooted-arm-capacity/parents.json')['rows']}
    bank=[r['vertex_sequence'] for r in read(M.parent/'work/bank9.json')]
    cases=read(W/'equality.json')
    result={}
    with TemporaryDirectory() as directory:
        for tag,row in cases.items():
            if row['status']!='catalogue_complete':
                continue
            both=row['require_both_crossings']
            if not both and not row.get('exact_original_facet'):
                continue
            assert not row['near']
            d,j,m=map(int,tag.split('-')[:3])
            core=donors[d][j:j+m+1]
            placed,names=placements(core,bank)
            recorded={names[r['index'],r['orientation'],r['start']] for r in row['archive_placements']}
            assert len(recorded)==len(row['archive_placements']) and recorded==placed.keys()
            f=formula(core,both,placed,row['cycles'])
            info=certificate(f,row,Path(directory)/'instance.cnf')
            result[tag]=dict(archive_placements=len(placed),internal_placements=sum(x>0 for x in placed.values()),
                             recorded=row['archive_placements'],both_crossings=both,certificate=info)
    (HERE/'equality-audit.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(len(result),'independently reconstructed 191-edge fixed-native formulas')


if __name__=='__main__':
    main()
