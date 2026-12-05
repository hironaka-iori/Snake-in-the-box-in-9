"""List all original-facet placements permitting a genuine return at the 92-edge threshold."""
from itertools import product
from pathlib import Path
import json
from chamber_cover import runs, canon
from check_windows import shape

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
N=[set(v^(1<<j) for j in range(8)) for v in range(256)]


def pieces(sites):
    left=set(sites)
    result=[]
    while left:
        ends=sorted(v for v in left if len(N[v]&sites)<2)
        if not ends:
            return None
        path=[ends[0]]
        left.remove(path[0])
        for v in path:
            ns=N[v]&left
            if len(ns)>1:
                return None
            if ns:
                w,=ns
                left.remove(w)
                path.append(w)
        result.append(path)
    return result


def charts(path,even=True):
    native=set(path)
    hs=[v for v in range(256) if v not in native and not N[v]&native]
    for mask in range(1<<len(hs)):
        extra={v for j,v in enumerate(hs) if (mask>>j)&1}
        parts=pieces(extra)
        if parts is None or not any(len(p)>=3 for p in parts):
            continue
        allparts=[path,*parts]
        options=[]
        for p in allparts:
            if len(p)==1:
                options.append([((p[0],),p[0])])
            else:
                choices=[((p[0],),p[-1]),((p[-1],),p[0])]
                if len(p)>=3:
                    choices.append(((p[0],p[-1]),None))
                options.append(choices)
        for designated in product(*options):
            if not any(len(cross)==2 for cross,_ in designated[1:]):
                continue
            tips=[e for cross,e in designated if e is not None]
            if len(tips)>2 or (even and len({v.bit_count()%2 for v in tips})>1):
                continue
            ports=sorted(v for cross,_ in designated for v in cross)
            assert all(x==y or (x^y).bit_count()>1 for x in ports for y in ports)
            yield dict(run=list(path),other=sorted(extra),ports=ports,native_tips=tips)


def chart_key(row):
    options=[]
    for r in (row['run'],row['run'][::-1]):
        axes=list(dict.fromkeys(a^b for a,b in zip(r,r[1:])))
        def transform(v):
            return sum(1<<j for j,bit in enumerate(axes) if (r[0]^v)&bit)
        options.append((tuple(map(transform,r)),tuple(sorted(map(transform,row['other']))),
                        tuple(sorted(map(transform,row['ports'])))))
    return min(options)


def main():
    read=lambda f:json.loads(f.read_bytes())
    donors={r['donor_index']:r['path'] for r in read(M/'248-rooted-arm-capacity/parents.json')['rows']
            if r['donor_index'] in (30,49,59,69,73)}
    old={k:r['middle'] for k,r in read(M/'282-eight-dimensional-middle-in-the-full-cube/geometry.json').items()}
    old['central91']=read(M/'284-unrestricted-93-edge-middle/decisions.json')['central-91']['core']
    rows={}
    for ell in (93,92):
        for d,p in donors.items():
            for o in range(len(p)-ell):
                core=p[o:o+ell+1]
                groups=[]
                for run in runs(tuple(core)):
                    configurations=list(charts(run))
                    assert configurations==list(charts(run,False))
                    if not configurations:
                        continue
                    inherited=None
                    for name,older in old.items():
                        if any(shape(run[i:i+len(older)])==shape(older) for i in range(len(run)-len(older)+1)):
                            inherited=name
                            break
                    groups.append(dict(run=list(run),inherited=inherited,charts=configurations))
                rows[f'{d}-{o}-{ell}']=dict(groups=groups)
    data={}
    for ell in (93,92):
        layer={k:v for k,v in rows.items() if k.endswith('-'+str(ell))}
        viable={k for k,x in layer.items() if any(g['inherited'] is None for g in x['groups'])}
        geometries={}
        port_choices={}
        edits={}
        for key in sorted(viable):
            for g in layer[key]['groups']:
                if g['inherited'] is not None:
                    continue
                for c in g['charts']:
                    r,extra=canon(g['run'],set(c['other']))
                    # A native configuration is determined by its whole occupied
                    # set and its long component, irrespective of the port choices.
                    geometries.setdefault((tuple(r),tuple(extra)),set()).add(key)
                    port_choices[chart_key(c)]=len(c['native_tips'])
                    donor=int(key.split('-')[0])
                    occupied=set(c['run'])|set(c['other'])
                    original=set(donors[donor])
                    pair=len(original-occupied),len(occupied-original)
                    edits.setdefault(str(pair),set()).add(key)
        data[str(ell)]=dict(total=len(layer),before_transfer=sum(bool(x['groups']) for x in layer.values()),
                            after_transfer=sorted(viable),native_geometries=len(geometries),
                            isometry_classes_with_ports=len(port_choices),
                            endpoint_colour_cases_at_192=sum(1 if n else 2 for n in port_choices.values()),
                            edits={k:sorted(v) for k,v in edits.items()},
                            groups=[sorted(v) for v in geometries.values()])
    (HERE/'native-return-families.json').write_text(json.dumps(dict(summary=data,rows=rows,
        same_without_endpoint_colour=True),separators=(',',':'))+'\n')
    print([(k,x['total'],x['before_transfer'],len(x['after_transfer']),x['native_geometries']) for k,x in data.items()])


if __name__=='__main__':
    main()
