"""Move to the tip pair 1 and 97, retaining the two components containing native sites."""
from transfer import HERE,PREV,read,PREVIOUS,catalogue
import json,runpy
import sys

helpers=runpy.run_path(str(PREV/'geometry/joins.py'))
search=helpers['search']


def main():
    paths=read(PREVIOUS/'paths-34.json.gz')
    ids=[i for i,p in enumerate(paths) if (p[0],p[-1])==(1,97)]
    rows={r['id']:r for r in catalogue(ids,[42])}
    seen=set()
    for file in sorted(HERE.glob('*.json')):
        if not file.name.startswith(('witness-','transfer-')):
            continue
        source=file.name
        v=read(file)['vertices']
        F=frozenset(x for x in v if x>=256)
        if F in seen:
            continue
        seen.add(F)
        t=97 if 97 in v and 353 in v and 26 in v and 282 in v else 1
        assert t in v and t+256 in v
        best=search(HERE/source,t,rows,6,int(sys.argv[1]))
        for i,p in best.items():
            assert len(p)==len(set(p)) and set(p)&set(range(256))==rows[i]['native']
            assert {257,353,417,434}<=set(p)
            for j,u in enumerate(p):
                assert all(((u^p[k]).bit_count()==1)==(k+1==j) for k in range(j))
            file=HERE/f'joined-{i}.json'
            if not file.exists() or read(file)['edges']<len(p)-1:
                file.write_bytes((json.dumps(dict(vertices=p,edges=len(p)-1,index34=i,
                                 source=source),separators=(',',':'))+'\n').encode())
        print(source,[(i,len(p)-1) for i,p in best.items()])


if __name__=='__main__':
    main()
