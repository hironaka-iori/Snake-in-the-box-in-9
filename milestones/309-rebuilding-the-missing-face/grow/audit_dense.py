"""Independently evaluate stored dense witnesses, component sums, and template incidence."""
from pathlib import Path
from math import comb
from collections import Counter
import json
HERE=Path(__file__).resolve().parent
DENSE=HERE.parent/'dense'
def main():
    report=[]
    for f in sorted(DENSE.glob('q*.json')):
        a=json.loads(f.read_bytes());n=a['dimension'];half=1<<(n-1)
        for r in a['rows']:
            d=r['deficit'];groups={int(k):v for k,v in r['by_components'].items()}
            ou1={int(k):v for k,v in r['one_outside_by_components'].items()}
            ou2={int(k):v for k,v in r.get('two_outside_by_components',{}).items()}
            assert sum(groups.values())==r['total'] and sum(ou1.values())==r['one_outside'] and sum(ou2.values())==r.get('two_outside',0)
            assert all(groups.get(k,0)>=ou1.get(k,0)+ou2.get(k,0) for k in set(ou1)|set(ou2))
            assert sum(groups.values())-sum(ou1.values())-sum(ou2.values())==a['labelled_templates']*comb(half,d)
        for r in a['exact_edge_maxima']:
            t=r['five_cube_mask'];u={v for v in range(2*half) if ((t>>(v&31))&1)!=((v>>5).bit_count()%2)}
            delete=set(r['deleted_vertices']);ins=set(r.get('added_vertices',[]))
            if r.get('added_vertex') is not None:ins.add(r['added_vertex'])
            assert ins.isdisjoint(u) and delete<=u
            vertices=u-delete|ins
            assert len(vertices)==half-r['deficit']
            parent={v:v for v in vertices};deg=Counter();edges=0
            def root(v):
                while parent[v]!=v:v=parent[v]
                return v
            for v in vertices:
                for d in range(n):
                    w=v^(1<<d)
                    if w<v or w not in vertices:continue
                    i,j=root(v),root(w)
                    assert i!=j
                    parent[i]=j;deg[v]+=1;deg[w]+=1;edges+=1
            assert max(deg.values(),default=0)<=2
            assert r['components']==len(vertices)-edges and r['edges']==edges
            first=next(row for row in a['rows'] if str(r['components']) in row['by_components'])
            assert r['deficit']==first['deficit']
        report.append(dict(file=f.name,rows=len(a['rows']),checked_extremal_witnesses=len(a['exact_edge_maxima']),
                 labelled_templates=a['labelled_templates']))
    (HERE/'dense-audit.json').write_text(json.dumps(report,indent=2)+'\n',encoding='ascii')
    print(sum(r['checked_extremal_witnesses'] for r in report))
if __name__=='__main__':main()
