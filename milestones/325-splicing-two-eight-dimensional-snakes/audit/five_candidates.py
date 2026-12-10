"""Collect independently generated five-outside carrier forests at the four eligible placements."""
from collections import Counter
import gzip
import json
from outside_cover import HERE, bits, frame, read, relative_permutation


def main():
    a=read(HERE.parent/'self-results.json')['labels']['donor-20']
    placements=read(HERE.parent/'outside-native.json')['5']['possible_frames']
    summaries={}
    for rank,shift in placements:
        p=relative_permutation(rank,8)
        b=[shift^sum(1<<p[k] for k in range(8) if v>>k&1) for v in a]
        possible={}
        result=frame(a,b,5,possible)
        line=[*a,*[v+256 for v in b]]
        groups=Counter((mask.bit_count(),capacity) for mask,capacity in possible.items())
        summaries[str(rank)+','+str(shift)]=dict(rank=rank,translation=shift,carrier_count=len(possible),
            carrier_counts=[dict(omitted=k,capacity=c,count=num) for (k,c),num in sorted(groups.items())],
            all_parent_vertices=line,deleted_position_masks=[hex(mask) for mask in sorted(possible)])
        print(rank,shift,len(possible),result['best_leaf_capacity'])
    output=json.dumps(summaries,separators=(',',':'))+'\n'
    (HERE/'five-carriers.json.gz').write_bytes(gzip.compress(output.encode(),mtime=0))


if __name__=='__main__':
    main()
