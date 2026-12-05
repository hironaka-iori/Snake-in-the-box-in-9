"""Linear-time coloured return-packing bounds on an undominated forest."""
from collections import Counter
from pathlib import Path
import json
from check_crossings import bound

HERE=Path(__file__).resolve().parent


def maximum(holes,colour=None,through=False):
    """Return the packing bound, or None if the undominated graph contains a cycle."""
    adj={v:[v^(1<<a) for a in range(8) if (v^(1<<a)) in holes] for v in holes}
    parent={}
    order=[]
    roots=[]
    for v in sorted(holes):
        if v in parent:
            continue
        roots.append(v)
        parent[v]=None
        stack=[v]
        while stack:
            x=stack.pop()
            order.append(x)
            for w in adj[x]:
                if w==parent[x]:
                    continue
                if w in parent:
                    return None
                parent[w]=x
                stack.append(w)
    states={}
    def merge(table,child):
        result={}
        for (open_size,s),value in table.items():
            for (size,t),score in states[child].items():
                if open_size and open_size+size>3:
                    continue
                end_count=s+t
                pending=open_size+size if open_size else 0
                weight=value+score
                if not open_size:
                    if size==2:
                        continue
                    if size==1:
                        if colour is not None and child.bit_count()%2!=colour:
                            continue
                        end_count+=1
                        weight+=int(not through)
                    if size==3:
                        weight+=1 if through else 2
                if end_count<=2:
                    key=pending,end_count
                    result[key]=max(result.get(key,-1),weight)
        return result
    for v in reversed(order):
        table={(0,0):0,(1,0):0}
        for child in adj[v]:
            if parent[child]==v:
                table=merge(table,child)
        states[v]=table
    table={(0,0):0}
    for v in roots:
        table=merge(table,v)
    return max(table.values())+(0 if through else 2)


def main():
    donors=json.loads((HERE.parents[1]/'248-rooted-arm-capacity/parents.json').read_bytes())['rows']
    stats=Counter()
    seen=set()
    examples={}
    for donor in donors:
        seq=donor['path']
        for ell in range(86,len(seq)):
            for offset in range(len(seq)-ell):
                core=tuple(seq[offset:offset+ell+1])
                if core in seen:
                    continue
                seen.add(core)
                holes={v for v in range(256) if all((v^w).bit_count()>1 for w in core)}
                cap=maximum(holes)
                stats['intervals']+=1
                if cap is None:
                    stats['cyclic']+=1
                    continue
                stats['forests']+=1
                if len(holes)>12:
                    continue
                for colour,through in ((None,False),(0,False),(1,False),(None,True)):
                    assert maximum(holes,colour,through)==bound(core,through,colour)
                stats['four_independent_subset_comparisons']+=1
                if cap not in examples:
                    examples[cap]=dict(donor=donor['donor_index'],offset=offset,edges=ell,holes=sorted(holes))
    out=dict(counts=stats,examples=examples)
    (HERE/'forest-audit.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(stats)


if __name__=='__main__':
    main()
