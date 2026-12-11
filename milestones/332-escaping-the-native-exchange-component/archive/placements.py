"""List distinct far supports under all isometries matching the prescribed short return."""
from itertools import groupby,permutations
from pathlib import Path
import gzip
import json

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
PRIOR=M/'331-rebuilding-the-longer-return'


def read(p):
    return json.loads(gzip.decompress(p.read_bytes()) if p.suffix=='.gz' else p.read_bytes())


def bits(s): return sum(1<<v for v in s)


def project(p,images,shift):
    shifts=[0]
    for b in images:
        shifts += [x^(1<<b) for x in shifts]
    return [shifts[v]^shift for v in p]


def mappings(p,short):
    for axis in range(9):
        groups=[list(g) for _,g in groupby(p,lambda v:(v>>axis)&1)]
        offset=0
        for i,g in enumerate(groups):
            if 0<i<len(groups)-1 and len(g)==14:
                for target in (short,short[::-1]):
                    spec={axis:8}
                    for u,v,a,b in zip(g,g[1:],target,target[1:]):
                        x=(u^v).bit_length()-1
                        y=(a^b).bit_length()-1
                        if x in spec and spec[x]!=y or y in spec.values() and spec.get(x)!=y:
                            break
                        spec[x]=y
                    else:
                        free=sorted(set(range(9))-set(spec))
                        available=sorted(set(range(9))-set(spec.values()))
                        for order in permutations(available):
                            images=[(spec|dict(zip(free,order)))[k] for k in range(9)]
                            zero=sum((g[0]>>k&1)<<images[k] for k in range(9))
                            shift=target[0]^zero
                            q=project(p,images,shift)
                            assert q[offset:offset+14]==target and q[offset-1]==target[0]+256
                            assert q[offset+14]==target[-1]+256
                            yield bits(v-256 for v in q if v>=256),dict(offset=offset,source_axis=axis,
                                      images=images,shift=shift,reversed_short=target!=short)
            offset+=len(g)


def main():
    short,=read(PRIOR/'maximum-18.json.gz')
    bank=read(M.parent/'work/bank9.json')
    seen={}
    alignments=0
    for i,row in enumerate(bank):
        for f,transform in mappings(row['vertex_sequence'],short):
            alignments+=1
            info=seen.setdefault(f,dict(occurrences=0,donors=[],placed=dict(record=i,**transform)))
            info['occurrences']+=1
            if not info['donors'] or info['donors'][-1]!=i:
                info['donors'].append(i)
    total=len({i for r in seen.values() for i in r['donors']})
    assert (alignments,total)==(4974,127)
    ordered=[dict(far_hex=format(f,'x'),**v) for f,v in sorted(seen.items())]
    (HERE/'far-alignments.json.gz').write_bytes(gzip.compress(json.dumps(ordered,separators=(',',':')).encode(),mtime=0))
    print(alignments,total,len(seen))


if __name__=='__main__':main()
