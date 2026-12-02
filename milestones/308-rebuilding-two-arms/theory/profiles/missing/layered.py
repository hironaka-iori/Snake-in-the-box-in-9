"""Construct a single induced snake visiting the four components of the missing type."""
from collections import deque
from itertools import permutations, product
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from census import verify,load

def main():
    row=next(r for r in load(HERE.parents[1]/'direct_faces.json')['orbits_of_16'] if r['orbit']==960)
    S={v for v in range(32) if row['mask']>>v&1}
    neighbours=lambda x:[x^(1<<a) for a in range(5)]
    todo=set(S);components=[]
    while todo:
        start=next(x for x in todo if sum(v in todo for v in neighbours(x))<=1)
        run=[start];todo.remove(start)
        while True:
            cand=[v for v in neighbours(run[-1]) if v in todo]
            if not cand:break
            v=cand[0];run.append(v);todo.remove(v)
        components.append(run)
    def connection(start,end):
        q=deque([[start]]);seen={start}
        while q:
            p=q.popleft()
            for v in neighbours(p[-1]):
                if v==end:return p+[v]
                if v in S or v in seen:continue
                seen.add(v);q.append(p+[v])
    cores={}
    for order in permutations(components):
        for signs in product(*[(-1,1) if len(x)>1 else (1,) for x in order]):
            runs=[p[::s] for p,s in zip(order,signs)]
            out=runs[0][:]
            for j,(a,b) in enumerate(zip(runs,runs[1:])):
                part=connection(a[-1],b[0])
                if part is None:break
                out += [v | (1<<(5+j)) for v in part]+b
            else:
                verify(out,8,False)
                assert {v for v in out if v<32}==S
                cores[tuple(out)]=dict(vertices=out,edges=len(out)-1,intervals=runs)
    assert cores
    result=dict(face_mask=row['mask'],components=components,cores=list(cores.values()))
    (HERE/'layered-cores.json').write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='ascii')
    print(len(cores),max(r['edges'] for r in cores.values()))
if __name__=='__main__':main()
