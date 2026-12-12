"""Try the compulsory mirror changes from archived far occupations against outside returns."""
from collections import Counter
from hashlib import sha256
from itertools import groupby
import json
from repair import HERE,G,mask,vertices,valid_order,checked,read
from scan import short_twelves


def main():
    M=G.parent
    base=read(M/'332-escaping-the-native-exchange-component/archive/far-alignments.json.gz')
    fars={int(r['far_hex'],16):[f'191 alignment {i}'] for i,r in enumerate(base)}
    for bank in ['191','190','189','189-extra','188']:
        data=read(HERE/f'bank-{bank}.json.gz')['exact_two_returns']
        for group,rows in data.items():
            for r in rows:
                mask_f=mask(v-256 for v in r['vertices'] if v>=256)
                fars.setdefault(mask_f,[]).append(f'{bank}/{r["archive_index"]}/{group}')
    g=read(G/'census.json')
    a,b=g['fixed'];a=[42]+a
    long=read(G/'maximum-59.json.gz')
    outside=[r['id'] for r in read(G/'geometry/classification.json.gz')['placements'] if r['old_id'] is None]
    unique,=read(G/'maximum-18.json.gz')
    alternative=short_twelves(set(g['regions'][0]['sites']))[10]
    results={}
    for name,s in [('13',unique),('12-10',alternative)]:
        profiles=[]
        for i in outside:
            l=long[i]
            near=mask(a+b+s+l);ban=mask(a[1:-1]+b[1:-1]+s[1:-1]+l[1:-1])
            ports=mask([s[0],s[-1],l[0],l[-1]])
            profiles.append((i,near,ban,ports))
        hits=[];counts=Counter()
        for f,labels in fars.items():
            for i,near,ban,ports in profiles:
                drops=f&ban;new=ports&~f
                if drops.bit_count()>5 or new.bit_count()>3: continue
                F=(f^drops)|new
                total=near.bit_count()+F.bit_count()
                if total<189:continue
                counts['screened']+=1
                q=valid_order(near|(F<<256))
                if not q:continue
                checked(q,9)
                h=sha256(','.join(map(str,q)).encode()).hexdigest()[:12]
                w=f'mirror-{len(q)-1}-short{name}-long{i}-{h}.json'
                if not (HERE/w).exists():
                    (HERE/w).write_text(json.dumps(dict(edges=len(q)-1,vertices=q,short=s,long=long[i],
                                long_index=i,extensions=[42],source_far=labels,
                                dropped_far=[256+u for u in vertices(drops)],
                                added_far=[256+u for u in vertices(new)],pairs=checked(q,9)),
                                separators=(',',':'))+'\n')
                hits.append(dict(source=labels,drops=drops.bit_count(),adds=new.bit_count(),file=w,index=i,edges=len(q)-1))
        results[name]=dict(distinct_far=len(fars),native_masks=len(profiles),counts=counts,hits=hits)
        print(name,len(fars),counts,len(hits),Counter((x['index'],x['edges']) for x in hits),flush=True)
    (HERE/'mirror-transfers.json').write_text(json.dumps(results,separators=(',',':'))+'\n')


if __name__=='__main__':main()
