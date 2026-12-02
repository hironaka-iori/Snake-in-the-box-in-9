"""Replace a saturated face by the absent type and retain induced portions of its donor."""
from itertools import combinations
from functools import lru_cache
import json
from search import HERE,ROOT,masks,load,verify,word
def main():
    rare=masks()
    @lru_cache(None)
    def near(m):return [v for v in rare if (v&m).bit_count()==14]
    donors=[row['vertex_sequence'] for row in load(ROOT/'work/bank9.json')]
    best=0;hits=[];pairs=joined=0
    for donor,q in enumerate(donors):
        old=set(q)
        for axes in combinations(range(9),5):
            others=[a for a in range(9) if a not in axes];labels=axes+tuple(others)
            packed={x:sum((x>>a&1)<<i for i,a in enumerate(labels)) for x in q}
            faces={}
            for y in packed.values():faces[y>>5]=faces.get(y>>5,0)|(1<<(y&31))
            for site,m in faces.items():
                if m.bit_count()!=16:continue
                for v in near(m):
                    pairs+=1
                    inside={sum(((w|site<<5)>>i&1)<<a for i,a in enumerate(labels)) for w in range(32) if v>>w&1}
                    points={x for x in q if packed[x]>>5!=site}|inside
                    adj={x:[x^1<<a for a in range(9) if x^1<<a in points] for x in points}
                    seed=next(iter(inside));connected={seed};stack=[seed]
                    while stack:
                        for z in adj[stack.pop()]:
                            if z not in connected:connected.add(z);stack.append(z)
                    if not inside<=connected or len(connected)<=best:continue
                    joined+=1
                    use=set();contact={x:0 for x in points}
                    def dfs(x,path,count):
                        nonlocal best
                        use.add(x);path.append(x);count+=x in inside
                        for z in adj[x]:contact[z]+=1
                        if count==16 and len(path)>best:
                            best=len(path);seq=[sum((a>>j&1)<<i for i,j in enumerate(labels))^(site<<5) for a in path]
                            verify(seq,9,False);hits.append(dict(edges=best-1,vertices=seq,donor=donor,axes=axes,site=site,induced_face_mask=v))
                        for y in adj[x]:
                            if y not in use and contact[y]==1:dfs(y,path,count)
                        for z in adj[x]:contact[z]-=1
                        path.pop();use.remove(x)
                    for x in connected:
                        if len(adj[x])<=1:dfs(x,[],0)
    (HERE/'exchanged.json').write_text(json.dumps(dict(compared=pairs,connected_improvers_examined=joined,entries=hits,best=best-1),separators=(',',':'))+'\n')
    print(pairs,joined,best-1)
if __name__=='__main__':main()
