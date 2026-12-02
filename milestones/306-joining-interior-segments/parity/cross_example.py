"""Recover the exact placements of two blocked 189-edge donors yielding a known 190."""
import json
from pathlib import Path
from seedpaths import facet_bank,shape,archive_windows
from corner import verify
HERE=Path(__file__).resolve().parent


def align(source,target):
    for reverse in (False,True):
        q=source[::-1] if reverse else source
        pairs=zip((a^b for a,b in zip(q,q[1:])),(a^b for a,b in zip(target,target[1:])))
        m={}
        for a,b in pairs:
            if (a in m and m[a]!=b) or (a not in m and b in m.values()):break
            m[a]=b
        else:
            unused=iter(sorted({1<<j for j in range(9)}-set(m.values())))
            for i in range(9):
                if 1<<i not in m:m[1<<i]=next(unused)
            def turn(v):return sum(y for x,y in m.items() if v&x)
            shift=turn(q[0])^target[0]
            assert [turn(v)^shift for v in q]==target
            return dict(reversed=reverse,axes=[m[1<<i].bit_length()-1 for i in range(9)],translation=shift)
    raise ValueError('No source placement')


def main():
    source=json.loads((HERE/'facet189-outside-190-trim0-0-1434-cap0.json').read_bytes())
    rows=[w for w in source['witnesses'] if len(w['square_corners'])==2];assert len(rows)==1
    w=rows[0];q=w['vertices'];assert w['free_ends']==[0,1];verify(q,9)
    original=q[:-1];parents=[];labels=[];alignments=[]
    bank=facet_bank('facet189');keys={shape(q):k for k,q in bank.items()}
    for i in w['square_corners']:
        p=original.copy();p[i]=p[i-1]^p[i]^p[i+1];verify(p,9)
        assert not any(all((v^site).bit_count()>=2 for site in ray[:-1]) for ray in (p,p[::-1])
                       for v in [ray[-1]^(1<<j) for j in range(9)])
        label=keys[shape(p)];parents.append(p);labels.append(label);alignments.append(align(bank[label],p))
    assert all(q[i] in (parents[0][i],parents[1][i]) for i in range(len(original)))
    d=dict(source=w['donor'],goal_190=w['catalogue_source'],parents=parents,positions=w['square_corners'],
           fixed_exterior=q[-1],free_ends=w['free_ends'],vertices=q,parents_in_299=labels,
           parent_placements=alignments,literal_extensions_at_either_end=[0,0],
           parents_in_190_191_windows=[shape(p) in archive_windows(189) for p in parents])
    (HERE/'crossover-190-construction.json').write_text(json.dumps(d,separators=(',',':'))+'\n')
    print(labels,alignments)
if __name__=='__main__':main()
