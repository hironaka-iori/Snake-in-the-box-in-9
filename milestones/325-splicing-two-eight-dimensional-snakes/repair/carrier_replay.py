"""Replay the independent exact-quota carriers for the fourth five-outside placement."""
from collections import Counter
import gzip
import json
from repair import HERE,save,solve


def main():
    source=HERE.parent/'audit/five-carriers.json.gz'
    row=json.loads(gzip.decompress(source.read_bytes()))['16328,130']
    vertices=row['all_parent_vertices'];host=set(vertices)
    results=[];counts=Counter()
    for encoded in row['deleted_position_masks']:
        omitted=int(encoded,16)
        assert omitted.bit_count()==10
        required={v for i,v in enumerate(vertices) if not omitted>>i&1}
        outcome=solve(host,required,5)
        groups=len(outcome['connected_groups_of_components'])
        counts[groups]+=1
        results.append(dict(omitted=encoded,connected_groups=groups,maximum=outcome['maximum']))
    assert len(results)==row['carrier_count']==144
    save(HERE/'carrier-replay.json',dict(rank=16328,shift=130,connected_group_counts=counts,results=results))
    print(len(results),counts,'best',max((r['maximum'] or 0 for r in results),default=None))


if __name__=='__main__':main()
