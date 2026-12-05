"""Independently enumerate arbitrary occupied native vertex subsets and crossing masks."""
from itertools import combinations
from pathlib import Path
import json
from check_constructions import signature

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
N=[{v^(1<<j) for j in range(8)} for v in range(256)]


def subsets(seq):
    for n in range(len(seq)+1):
        for group in combinations(seq,n):
            yield set(group)


def components(sites):
    left=set(sites)
    out=[]
    while left:
        queue=[left.pop()]
        for u in queue:
            fresh=N[u]&left
            left-=fresh
            queue.extend(fresh)
        out.append(set(queue))
    return out


def ordered(part,core):
    tip,other=sorted(v for v in part if len(N[v]&part)==1)
    p=[tip]
    while p[-1]!=other:
        options=(N[p[-1]]&part)-set(p)
        x,=options
        p.append(x)
    if p.index(core[0])>p.index(core[-1]):
        p.reverse()
    assert p[p.index(core[0]):p.index(core[0])+len(core)]==core
    return p


def main():
    read=lambda f:json.loads(f.read_bytes())
    donors={r['donor_index']:r['path'] for r in read(M/'248-rooted-arm-capacity/parents.json')['rows']}
    old={k:r['middle'] for k,r in read(M/'282-eight-dimensional-middle-in-the-full-cube/geometry.json').items()}
    old['central91']=read(M/'284-unrestricted-93-edge-middle/decisions.json')['central-91']['core']
    source=read(HERE/'native-return-families.json')
    result={}
    for ref,record in source['rows'].items():
        d,i,ell=map(int,ref.split('-'))
        core=donors[d][i:i+ell+1]
        middle=set(core[1:-1])
        ends={core[0],core[-1]}
        free={v for v in range(256) if v not in core and N[v].isdisjoint(middle) and len(N[v]&ends)<2}
        expected=set()
        for g in record['groups']:
            hits={name for name,prior in old.items() if any(signature(g['run'][j:j+len(prior)])==signature(prior)
                  for j in range(len(g['run'])-len(prior)+1))}
            assert g['inherited'] in hits if hits else g['inherited'] is None
            for c in g['charts']:
                expected.add((tuple(g['run']),tuple(c['other']),tuple(c['ports']),tuple(sorted(c['native_tips']))))
        actual=set()
        for extra in subsets(free):
            selected=set(core)|extra
            deg={v:len(N[v]&selected) for v in selected}
            if max(deg.values())>2:
                continue
            pieces=components(selected)
            if any(sum(deg[v] for v in piece)!=2*(len(piece)-1) for piece in pieces):
                continue
            central,=[piece for piece in pieces if core[0] in piece]
            native=ordered(central,core)
            others=selected-central
            if not any(piece!=central and len(piece)>=3 for piece in pieces):
                continue
            for crossed in subsets([v for v in selected if deg[v]<=1]):
                if any(crossed.isdisjoint(piece) for piece in pieces) or any(N[v]&crossed for v in crossed):
                    continue
                tips=[v for v in selected if deg[v]+int(v in crossed)==1]
                if len(tips)>2:
                    continue
                if not any(piece!=central and len(piece&crossed)==2 for piece in pieces):
                    continue
                assert len({v.bit_count()%2 for v in tips})<=1
                actual.add((tuple(native),tuple(sorted(others)),tuple(sorted(crossed)),tuple(sorted(tips))))
        assert actual==expected
        result[ref]=dict(native_subsets=1<<len(free),complete_port_configurations=len(actual))
    (HERE/'native-return-audit.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(len(result),'windows;',sum(r['native_subsets'] for r in result.values()),'native subsets;',
          sum(r['complete_port_configurations'] for r in result.values()),'matching labelled port configurations')


if __name__=='__main__':
    main()
