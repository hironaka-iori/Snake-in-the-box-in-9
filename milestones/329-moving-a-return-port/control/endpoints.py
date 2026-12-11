"""Enumerate all extensions to 98 that retain the whole labelled 96-edge control."""
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]


def grow(path):
    for v in (path[-1]^(1<<i) for i in range(8)):
        if v not in path and all((v^u).bit_count()!=1 for u in path[:-1]):
            yield path+(v,)


def check(q):
    assert len(q)==len(set(q)) and all(0<=x<256 for x in q)
    adjacent=sum((a^b).bit_count()==1 for i,a in enumerate(q) for b in q[i+1:])
    assert adjacent==len(q)-1 and all((a^b).bit_count()==1 for a,b in zip(q,q[1:]))
    native={v for v in q if v&64}
    ports={v for v in native if v^64 in q}
    return dict(edges=len(q)-1,distinct=len(q),unordered_pairs=len(q)*(len(q)-1)//2,
                adjacent=adjacent,native=sorted(native),ports=sorted(ports))


def main():
    parent=json.loads((M/'329-moving-a-return-port/geometry/eight-cube-control.json').read_bytes())
    before=tuple(parent['before'])
    frontier={before}
    sizes=[]
    for _ in range(2):
        frontier={extension for p in frontier for extension in
                  [*grow(p),*(s[::-1] for s in grow(p[::-1]))]}
        sizes.append(len(frontier))
    q=(132,133)+before
    assert q in frontier
    source,control,exchanged=map(check,(before,q,parent['after']))
    assert control['native']==source['native'] and control['ports']==source['ports']
    catalogue=json.loads((M/'248-rooted-arm-capacity/parents.json').read_bytes())['rows']
    carlson,=[r['path'] for r in catalogue if r['donor_index']==20]
    image=[0,1,7,3,4,5,6,2]
    f=lambda v:132^sum(1<<image[k] for k in range(8) if v>>k&1)
    assert q==tuple(map(f,carlson))
    output=dict(source=source,unchanged_native=control,exchanged_native=exchanged,
                other_original_vertex_extensions={str(i):k for i,k in zip((97,98),sizes)},
                all_98_edge_extensions_of_whole_donor=[list(x) for x in sorted(frontier)],
                exact_native_and_port_witness=list(q),carlson_axis_images=image,
                carlson_translation=132)
    (HERE/'witness.json').write_text(json.dumps(output,separators=(',',':'))+'\n',encoding='ascii')
    print(sizes,control['ports'])


if __name__=='__main__':
    main()
