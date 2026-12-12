"""Replay every Q9 order cited in this comparison, including its complete native occupation."""
from hashlib import sha256
from itertools import groupby
from census34 import HERE,PRIOR,read
import json


def main():
    q=read(HERE/'paths-34.json.gz')
    a,b=read(PRIOR/'census.json')['fixed'];s,=read(PRIOR/'maximum-18.json.gz')
    static={frozenset([42]+a),frozenset(b),frozenset(s)}
    parents=PRIOR.parent/'334-rebuilding-all-long-returns/near'
    rows=[]
    unique={}
    def inspect(label,order,i,edges):
        word=tuple(order)
        assert len(word)==edges+1==len(set(word)) and all(type(v) is int and 0<=v<512 for v in word)
        for x,u in enumerate(word):
            for y in range(x+1,len(word)):
                diff=u^word[y]
                assert (diff&(diff-1)==0)==(y-x==1)
        runs=[(f,frozenset(vs)) for f,vs in groupby(word,lambda v:v>=256)]
        assert {c for far,c in runs if not far}==static|{frozenset(q[i])}
        assert {frozenset(s),frozenset(q[i])}<={c for far,c in runs[1:-1] if not far}
        assert sum(v<256 for v in word)==99
        canonical=min(word,word[::-1])
        h=sha256(','.join(map(str,canonical)).encode()).hexdigest()
        pairs=len(word)*(len(word)-1)//2
        unique[h]=pairs
        rows.append(dict(source=label,edges=edges,index34=i,pairs=pairs,sha256=h))
    for r in read(HERE/'eight-seeds.json'):
        inspect('334/'+r['source_file'],read(parents/r['source_file'])['vertices'],r['index34'],189)
    orders=read(HERE/'witnesses.json.gz')
    placements=read(HERE/'placements.json.gz')
    assert len(placements)==len(orders)
    for r in placements:
        inspect('placements/'+r['witness'],orders[r['witness']],r['long34'],r['edges'])
    for r in read(HERE/'detours.json.gz'):
        for k,order in enumerate(r['orders']):
            inspect(f"detour/{r['archive']}/{r['index34']}/{k}",order,r['index34'],r['best_edges'])
    for name in ('archive-intervals','square-intervals','all-same-tip-intervals'):
        for r in read(HERE/f'{name}.json.gz'):
            if not r['witness']:continue
            x=r['witness'];inspect(f"{name}/{r['index34']}",x['vertices'],r['index34'],x['edges'])
            if name=='archive-intervals' and r['index34'] in (1621,1654):
                (HERE/f"witness-{x['edges']}-long34-{r['index34']}.json").write_text(json.dumps(
                    dict(**x,index34=r['index34'],pairs=rows[-1]['pairs']),separators=(',',':'))+'\n')
    summary=dict(orders=len(rows),pairs=sum(r['pairs'] for r in rows),unique_up_to_reversal=len(unique),
                 unique_pairs=sum(unique.values()),rows=rows)
    (HERE/'verification.json').write_text(json.dumps(summary,indent=1)+'\n')
    print({k:v for k,v in summary.items() if k!='rows'})


if __name__=='__main__':main()
