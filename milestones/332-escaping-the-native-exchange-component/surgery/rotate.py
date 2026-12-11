"""Move opposite-facet endpoints by a one-site exchange, then extend them."""
from argparse import ArgumentParser
from hashlib import sha256
import random
from time import perf_counter
from splice import HERE,prior,read
import json

def main():
    ap=ArgumentParser()
    ap.add_argument('source')
    ap.add_argument('seed',type=int)
    a=ap.parse_args()
    old=read(HERE/a.source)
    path=tuple(old['vertices'])
    p=read(prior/'maximum-59.json.gz')[old['long_index']]
    short,=read(prior/'maximum-18.json.gz')
    required={256+v for v in (p[0],p[-1],short[0],short[-1])}
    near=[sum(1<<(v^1<<j) for j in range(9)) for v in range(512)]
    rng=random.Random(a.seed)
    initial=sum(1<<v for v in path)
    seen={initial}
    queue=[(path,initial)]
    best=path
    expanded=0
    start=perf_counter()
    while queue and perf_counter()-start<.36:
        next_layer=[]
        for seq,sites in queue:
            expanded+=1
            for w in (seq,seq[::-1]):
                end=w[0]
                if end>=256 and end not in required and len(w)>=len(best)-3:
                    bits=sites^(1<<end)
                    if bits not in seen:
                        next_layer.append((w[1:],bits))
                        seen.add(bits)
                options=near[end]&~sites&(((1<<256)-1)<<256)
                while options:
                    bit=options&-options
                    options^=bit
                    v=bit.bit_length()-1
                    extra=(near[v]&sites)^(1<<end)
                    if extra&(extra-1):
                        continue
                    newbits=sites|bit
                    if extra:
                        j=w.index(extra.bit_length()-1)
                        removed=w[j-1]
                        if removed<256 or removed in required:
                            continue
                        newbits^=1<<removed
                        next_seq=w[j-2::-1]+(v,)+w[j:]
                    else:
                        next_seq=(v,)+w
                    if newbits not in seen:
                        seen.add(newbits)
                        next_layer.append((next_seq,newbits))
                        if len(next_seq)>len(best):
                            best=next_seq
        rng.shuffle(next_layer)
        next_layer.sort(key=lambda t:-len(t[0]))
        queue=next_layer[:100]
    assert len(set(best))==len(best) and all(((u^best[j]).bit_count()==1)==(j==i+1)
              for i,u in enumerate(best) for j in range(i+1,len(best)))
    out=HERE/'rotations.json'
    records=read(out) if out.exists() else []
    r=dict(source=a.source,seed=a.seed,best=len(best)-1,visits=expanded,seconds=round(perf_counter()-start,4))
    if len(best)>len(path):
        name='witness-'+str(len(best)-1)+'-'+sha256(bytes(str(list(best)),'ascii')).hexdigest()[:10]+'.json'
        (HERE/name).write_text(json.dumps(dict(vertices=best,edges=len(best)-1,long_index=old['long_index'],extensions=[42]))+'\n')
        r['file']=name
    records.append(r)
    out.write_text(json.dumps(records,separators=(',',':'))+'\n')
    print(r)

if __name__=='__main__':
    main()
