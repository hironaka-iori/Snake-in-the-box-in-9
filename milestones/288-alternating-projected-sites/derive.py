"""Prove rigidity by removing impossible midpoints using only unavoidable chords and face parity."""
from collections import Counter
from anchors import HERE,focus,save

def contradiction(ds):
    at={}
    for i,row in enumerate(ds):
        if len(row)==1:
            v=row[0]
            if v in at:return "repeated fixed site"
            at[v]=i
    root=list(range(len(ds)));delta=[0]*len(ds)
    def find(i):
        if root[i]!=i:
            p=root[i];root[i]=find(p);delta[i]^=delta[p]
        return root[i]
    def relation(i,j,b):
        a=find(i);c=find(j);s=delta[i]^delta[j]^b
        if a==c:return s==0
        root[c]=a;delta[c]=s;return True
    marked=set()
    for i,row in enumerate(ds):
        neighbours=[]
        for v in row:
            js={at[w] for bit in range(9) if (w:=v^(1<<bit)) in at and abs(at[w]-i)>1}
            neighbours.append(js)
        if all(neighbours):marked.add(i)
        for j in set.intersection(*neighbours):
            marked.add(j)
            if not relation(i,j,1):return "opposite-face constraints"
    for i in sorted(marked):
        if i+1 in marked and not relation(i,i+1,0):return "inconsistent face parities"
    return None

def derive(q,offset):
    ds=[]
    for i,v in enumerate(q):
        if i in (0,len(q)-1) or i%2==offset:ds.append([v])
        else:ds.append([v,q[i-1]^v^q[i+1]])
    removed=[]
    def simplify(rows,record):
        while True:
            if (reason:=contradiction(rows)):return reason
            progress=False
            for i,dom in enumerate(rows):
                if len(dom)==1:continue
                for value in list(dom):
                    rows[i]=[value];reason=contradiction(rows);rows[i]=dom
                    if reason:
                        dom.remove(value);record.append([i,value,reason]);progress=True;break
            if not progress:return None
    reason=simplify(ds,removed);assert reason is None
    unresolved=[i for i,row in enumerate(ds) if len(row)>1]
    visited=Counter()
    def branch(rows):
        visited["nodes"]+=1
        why=simplify(rows,[])
        if why:return 0
        pos=next((i for i,d in enumerate(rows) if len(d)>1),None)
        if pos is None:
            assert [r[0] for r in rows]==q
            return 1
        total=0
        for x in rows[pos]:
            new=[r[:] for r in rows];new[pos]=[x];total+=branch(new)
        return total
    count=branch([r[:] for r in ds]);assert count==1
    return dict(first_eliminations=removed,remaining_binary_positions=unresolved,branch_nodes=visited["nodes"],orders=count)
if __name__=="__main__":
    result={s:derive(focus(),s) for s in (0,1)}
    save(HERE/"rigidity-derivation.json",result)
    print({s:(len(r["first_eliminations"]),len(r["remaining_binary_positions"]),r["branch_nodes"]) for s,r in result.items()})
