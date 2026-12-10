"""Replay both broad-catalogue extremisers from the archived transition words."""
from collections import Counter
from itertools import groupby
from pathlib import Path
import gzip
import json

HERE=Path(__file__).resolve().parent
load=lambda p: json.loads(p.read_bytes())


def audit():
    data=load(HERE/'96plus-192.json')
    exact=load(HERE/'endpoint-96plus-192-460.json')
    archive=json.loads(gzip.decompress((HERE.parents[1]/'267-fixed-arm-extensions/donor-paths.json.gz').read_bytes()))
    rows={}
    for kind,record in exact['maximum'].items():
        source=data['opposite'][record['donor']]
        name,index=source['name'].split('-')
        assert name=='round267'
        donor=[0]
        for bit in bytes.fromhex(archive[int(index)][0]):
            donor.append(donor[-1]^(1<<bit))
        assert donor==source['path']
        axis=record['axis_permutation']
        assert sorted(axis)==list(range(8))
        graph=set(record['vertices'])
        occupied={x&255 for x in graph if x>=256}
        def vertex(site):
            mapped=record['translation']
            for bit,target in enumerate(axis):
                if donor[site]&(1<<bit):mapped^=1<<target
            return mapped
        def sites(i,j):
            s=1 if i<=j else -1
            return [vertex(k) for k in range(i,j+s,s)]
        p=record['vertices']
        fragments=[list(g) for _,g in groupby(p,key=lambda v:v>=256)]
        assert len(fragments)==4
        middle=sites(*record['middle_indices']);terminal=sites(*record['terminal_indices'])
        assert [v-256 for v in fragments[1]]==middle and [v-256 for v in fragments[3]]==terminal
        assert occupied==set(middle+terminal)
        ports=sorted(occupied & {x for x in graph if x<256})
        assert ports==sorted([middle[0],middle[-1],terminal[0]])
        assert len(graph)==len(p)==record['edges']+1
        degree={v:sum(v^(1<<b) in graph for b in range(9)) for v in graph}
        assert set(x for x,d in degree.items() if d==1)=={p[0],p[-1]}
        assert Counter(degree.values())=={1:2,2:len(p)-2}
        assert all((x^y).bit_count()==1 for x,y in zip(p,p[1:]))
        assert all(sum((x^y)==1<<b for b in range(9))==int(j==i+1)
                   for j,y in enumerate(p) for i,x in enumerate(p[:j]))
        rows[kind]=dict(edges=len(p)-1,pairs=len(p)*(len(p)-1)//2,ports=ports,
                        facet_runs=[len(f)-1 for f in fragments],archived_donor=source['name'],
                        native_windows=data['native'][record['native']]['windows'])
    assert exact['fixed_endpoint_maps']==4*2*2*40320*len(data['native'])*len(data['opposite'])
    result=dict(checked=rows,anchored_maps=exact['fixed_endpoint_maps'])
    (HERE/'witness-replay.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(result)


if __name__=='__main__':audit()
