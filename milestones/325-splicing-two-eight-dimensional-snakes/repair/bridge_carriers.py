"""A simultaneous bound on five one-site bridges for all independent eight-omission carriers."""
from collections import Counter
from itertools import combinations,product
import gzip
import json
from repair import HERE,NEAR,save

def positions(mask):
    while mask:
        b=mask&-mask;yield b.bit_length()-1;mask-=b

def screen(row):
    vertices=row['all_parent_vertices'];lookup={v:i for i,v in enumerate(vertices)}
    neighbours=[sum(1<<lookup[w] for w in NEAR[v] if w in lookup) for v in vertices]
    masks=[int(m,16) for m in row['deleted_position_masks']]
    allsites=(1<<198)-1;allrows=(1<<len(masks))-1
    missing=[0]*198;host=set(vertices);cross=[(i,j) for i,x in enumerate(vertices[:99])
                                                if (j:=lookup.get(x+256)) is not None]
    sizes=Counter()
    for c,removed in enumerate(masks):
        assert removed.bit_count()==8
        chosen=allsites^removed
        horizontal=(chosen&(chosen>>1)&~(1<<98)).bit_count()
        vertical=sum(bool(chosen&(1<<i)) and bool(chosen&(1<<j)) for i,j in cross)
        # The independent maximum capacity of 190 certifies that the 190
        # selected sites themselves are a linear forest with at most six parts.
        assert 190-horizontal-vertical==6
        # Any component with at most two sites has a vertex lacking both
        # horizontal neighbours, or is an isolated horizontal pair. Detect all
        # such cases by checking only horizontal tips and vertical incidences.
        tips=chosen&(~(chosen<<1)|~(chosen>>1)|(1<<98)|(1<<99))
        for i in positions(tips):
            adj=neighbours[i]&chosen
            assert adj and (adj.bit_count()!=1 or (neighbours[adj.bit_length()-1]&chosen).bit_count()!=1)
        sizes['six components, all at least three sites']+=1
        for j in positions(removed):missing[j]|=1<<c
    at_least=[allrows,0,0,0,0,0]
    needed_cache={}
    def possible(required):
        if required not in needed_cache:
            exact,one,two=allrows,allrows,allrows
            for v in positions(required):
                absent=missing[v]
                exact,one,two=exact&absent,(one&absent)|exact,(two&absent)|one
                if not two:break
            needed_cache[required]=two
        return needed_cache[required]
    qualifying=[]
    for w in sorted(set(range(512))-host):
        adjacent=[lookup[v] for v in NEAR[w]&host]
        if len(adjacent)<2:continue
        star=sum(1<<i for i in adjacent);valid=0
        for x,y in combinations(adjacent,2):
            pair=(1<<x)|(1<<y);must=star^pair
            both=allrows&~(missing[x]|missing[y])
            if not both:continue
            # To connect through w, each retained endpoint can have at most
            # one donor neighbour. Leaving one allowed covers degree zero too.
            for a,b in product(positions(neighbours[x]),positions(neighbours[y])):
                required=must|(neighbours[x]^(1<<a))|(neighbours[y]^(1<<b))
                if required&pair:continue
                valid|=both&possible(required)
        if valid:
            qualifying.append((w,valid))
            for n in range(5,0,-1):at_least[n]|=at_least[n-1]&valid
    candidates=list(positions(at_least[5]))
    return dict(carriers=len(masks),shape_counts=sizes,at_least_possible_bridges=[x.bit_count() for x in at_least],
                remaining_masks=[hex(masks[i]) for i in candidates])

def main():
    archive=json.loads(gzip.decompress((HERE.parent/'audit/five-carriers.json.gz').read_bytes()))
    data={name:screen(archive[name]) for name in ('0,32','512,169')}
    save(HERE/'bridge-carriers.json',data)
    print([(k,z['at_least_possible_bridges']) for k,z in data.items()])

if __name__=='__main__':main()
