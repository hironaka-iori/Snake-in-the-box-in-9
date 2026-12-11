"""Replay each far support from its archived source and reproduce the 192 threshold table."""
from collections import Counter
import json
from placements import HERE,M,PRIOR,read


def main():
    bank=read(M.parent/'work/bank9.json')
    archive=read(HERE/'far-alignments.json.gz')
    short=read(PRIOR/'maximum-18.json.gz')[0]
    data=read(PRIOR/'census.json')
    a,b=data['fixed']
    supports=[]
    for r in archive:
        raw=bank[r['placed']['record']]['vertex_sequence']
        transform=r['placed']
        inverse=transform['images']
        assert sorted(inverse)==list(range(9))
        # Interpret each input bit separately, independently of the source's
        # doubling-based isometry routine.
        placed=[transform['shift']^sum(1<<inverse[j] for j in range(9) if v>>j&1) for v in raw]
        i=transform['offset']
        assert placed[i:i+14]==(short[::-1] if transform['reversed_short'] else short)
        assert placed[i-1]==placed[i]+256 and placed[i+14]==placed[i+13]+256
        F={v-256 for v in placed if v>=256}
        assert sum(1<<v for v in F)==int(r['far_hex'],16)
        supports.append(frozenset(F))
    assert len(set(supports))==2076 and sum(r['occurrences'] for r in archive)==4974
    table=read(HERE/'forest-192.json')
    replay={}
    for key,row in table.items():
        extra=[] if key=='none' else list(map(int,key.split('+')))
        arms=[([42] if 42 in extra else [])+a,([193] if 193 in extra else [])+b]
        observed=Counter()
        for F in supports:
            if len(F)+sum(map(len,arms))+14+36<193:
                observed['cardinality']+=1
            elif any(x in F for p in arms for x in p[1:-1]):
                observed['fixed mirror']+=1
            else:
                crossing=[(p[0],p[-1]) for p in arms]
                assert any(all(v not in F for v in pair) or
                           any(v in F and sum((w^v).bit_count()==1 for w in F)>=2 for v in pair)
                           for pair in crossing)
                observed['fixed port']+=1
        assert observed==row['screen_counts']
        replay[key]=observed
    (HERE/'threshold-replay.json').write_text(json.dumps(replay,indent=1)+'\n')
    print(replay)


if __name__=='__main__':main()
