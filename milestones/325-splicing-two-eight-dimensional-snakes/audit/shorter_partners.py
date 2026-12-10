"""Recheck the shorter Q7 partners in the one-crossing 96/97-edge constructions."""
from collections import Counter
import json
from prefix_audit import HERE, M, induced, read
from seven_boundary import shape


def elongate(core):
    seen=set()
    best=tuple(core)
    todo=[tuple(core)]
    while todo:
        path=todo.pop()
        if path in seen:
            continue
        seen.add(path)
        best=max(best,path,key=len)
        for left in (False,True):
            u=path[0] if left else path[-1]
            rest=path[1:] if left else path[:-1]
            for b in range(7):
                w=u^(1<<b)
                if w in path or any((v^w).bit_count()==1 for v in rest):
                    continue
                todo.append((w,)+path if left else path+(w,))
    induced(best,7)
    return len(seen),list(best)


def main():
    source=read(M/'270-optimal-seven-dimensional-arms/q8-primer-arms.json')
    parent_rows=read(M/'270-optimal-seven-dimensional-arms/palani-q7.json')['paths']
    optimal={shape(r['q7_parent']) for r in parent_rows.values()}
    results={}
    window_shapes={e:{shape(p[i:i+e+1]) for r in parent_rows.values() for p in [r['q7_parent']]
                       for i in range(len(p)-e)} for e in (45,46)}
    for code,row in source.items():
        partner=row['partner']
        joint=row['joined_q8']
        induced(partner,7)
        induced(joint,8)
        near=[v for v in joint if v<128]
        far=[v-128 for v in joint if v>=128]
        assert len(near)==51 and shape(near) in optimal and shape(far)==shape(partner)
        e=len(partner)-1
        assert len(joint)-1==50+e+1==row['q8_edges']
        assert shape(partner) not in window_shapes[e]
        count,witness=elongate(partner)
        assert len(witness)<=50
        results[code]=dict(joined_edges=len(joint)-1,partner_edges=e,
            partner_shape=''.join(map(str,shape(partner))),extension_states=count,max_extension_edges=len(witness)-1,
            attaining_extension=witness)
    (HERE/'shorter-partner-evidence.json').write_text(json.dumps(results,separators=(',',':'))+'\n',
                                                      encoding='utf8',newline='\n')
    print(Counter((r['joined_edges'],r['max_extension_edges']) for r in results.values()),
          'partner classes',Counter(v[0] for v in {(r['partner_edges'],r['partner_shape']) for r in results.values()}))


if __name__=='__main__':
    main()
