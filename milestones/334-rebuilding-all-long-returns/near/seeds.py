"""Export high near-record seeds and compare their native and far support to nearby records."""
from collections import Counter
from itertools import groupby
from scan import HERE,G,read,checked
import json


def main():
    bank={k:read(HERE/f'bank-{k}.json.gz')['exact_two_returns'] for k in ('191','190','189','189-extra','188')}
    ref=read(G.parent/'332-escaping-the-native-exchange-component/archive/witness-191-5f011d52cdb6.json')['vertices']
    base_far={v for v in ref if v>=256}
    long=read(G/'maximum-59.json.gz')
    geo=read(G/'geometry/classification.json.gz')['placements']
    short,=read(G/'maximum-18.json.gz')
    output={}
    for k,label in [('189','13-34'),('189','12-34'),('188','12-35')]:
        for r in bank[k][label]:
            if k=='188' and r['long_index_if_35']!=378:continue
            p=r['vertices'];F={v for v in p if v>=256}
            native={v for v in p if v<256}
            l=set(r['long'])
            t=set(r['short'])
            full_long=[dict(long_id=i,old_exchange_id=geo[i]['old_id'],new_sites=sorted(set(q)-l),
                            missing_far_tips=sorted({q[0]+256,q[-1]+256}-F))
                       for i,q in enumerate(long) if l<=set(q)]
            nearest=[]
            for donor in bank['191']['13-35']+bank['191']['12-35']:
                path=donor['vertices'];far={v for v in path if v>=256};near=set(path)-far
                nearest.append((len(native^near)+len(F^far),donor['archive_index'],
                                sorted(native-near),sorted(near-native),sorted(F-far),sorted(far-F)))
            distance=min(z[0] for z in nearest)
            name=f'witness-{k}-{label}-archive-{r["archive_index"]}.json'
            info=r|dict(source_bank=k,near_native_extra_against_13=sorted(t-set(short)),
                     near_native_missing_against_13=sorted(set(short)-t),containing_maximum_longs=full_long,
                     nearest_exact_191=[dict(archive_index=j,native_in_seed=plus,native_in_record=minus,
                        far_in_seed=fp,far_in_record=fm) for d,j,plus,minus,fp,fm in sorted(nearest) if d==distance],
                     far_removed_from_507=sorted(base_far-F),far_added_to_507=sorted(F-base_far),
                     horizontal_runs=[list(g) for _,g in groupby(p,lambda v:v>>8)],pairs=checked(p,9))
            (HERE/name).write_text(json.dumps(info,separators=(',',':'))+'\n')
            output[name]=dict(long_tips=r['long_tips'],short_tips=r['short_tips'],long_id=r['long_index_if_35'],
                              closest_191_distance=distance,source_id=r['archive_index'])
    (HERE/'seeds.json').write_text(json.dumps(output,indent=1)+'\n')
    print(len(output))


if __name__=='__main__': main()
