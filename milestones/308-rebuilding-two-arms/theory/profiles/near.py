"""Find all one-vertex completions of the actual 31-vertex six-dimensional faces."""
from census import HERE,groups
from collections import Counter
import gzip,json

def is_forest(points,axes):
    adj={v:{v^(1<<a) for a in axes}&points for v in points}
    if any(len(s)>2 for s in adj.values()):return False
    todo=set(points)
    while todo:
        start=todo.pop();stack=[start];leaves=0
        while stack:
            x=stack.pop();leaves+=len(adj[x])<=1
            for y in adj[x]:
                if y in todo:todo.remove(y);stack.append(y)
        if leaves==0:return False
    return True

def main():
    profiles=json.loads(gzip.decompress((HERE/'per-witness.json.gz').read_bytes()))['witnesses']
    donors,_,_=groups();rows=[]
    for src,n,l,i,cyc,q in donors:
        group=f'Q{n}-{src}-{l}';obs=profiles[group][i]['6']
        if not obs['histogram'][-2]:continue
        assert obs['histogram'][-2]==1
        face=obs['first_examples'][1];ax=face['free_axes'];outset=face['fixed_part'];free=sum(1<<a for a in ax)
        old={v for v in q if v&~free==outset}
        completions=[]
        for v in range(1<<n):
            if v&~free!=outset or v in old or not is_forest(old|{v},ax):continue
            touches=[j for j,u in enumerate(q) if (u^v).bit_count()==1]
            completions.append(dict(vertex=v,face_degree=sum((u^v).bit_count()==1 for u in old),
                              full_path_neighbours=touches,full_path_induced_linear_forest=is_forest(set(q)|{v},range(n))))
        rows.append(dict(group=group,source=i,axes=ax,fixed_part=outset,completions=completions))
    (HERE/'q6-completions.json').write_text(json.dumps(rows,indent=2)+'\n',encoding='ascii')
    print(Counter((r['group'],len(r['completions'])) for r in rows))
    print(Counter((r['group'],c['face_degree'],len(c['full_path_neighbours'])) for r in rows for c in r['completions']))
if __name__=='__main__':main()
