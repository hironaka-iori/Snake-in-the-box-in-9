"""A simultaneous bound on five one-site bridges for all independent eight-omission carriers."""
from collections import Counter
from itertools import combinations,product
import gzip
import json
from repair import HERE,NEAR,ordered,save,solve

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
    sizes=Counter();regular=0;exceptions=[]
    for c,removed in enumerate(masks):
        assert removed.bit_count()==8
        chosen=allsites^removed
        horizontal=(chosen&(chosen>>1)&~(1<<98)).bit_count()
        vertical=sum(bool(chosen&(1<<i)) and bool(chosen&(1<<j)) for i,j in cross)
        # The independent maximum capacity of 190 certifies that the 190
        # selected sites themselves are a linear forest with at most six parts.
        six=190-horizontal-vertical==6
        # Any component with at most two sites has a vertex lacking both
        # horizontal neighbours, or is an isolated horizontal pair. Detect all
        # such cases by checking only horizontal tips and vertical incidences.
        tips=chosen&(~(chosen<<1)|~(chosen>>1)|(1<<98)|(1<<99))
        short=False
        for i in positions(tips):
            adj=neighbours[i]&chosen
            if not adj or (adj.bit_count()==1 and (neighbours[adj.bit_length()-1]&chosen).bit_count()==1):
                short=True;break
        if six and not short:
            sizes['six components, all at least three sites']+=1;regular|=1<<c
        else:
            sizes['other shape']+=1;exceptions.append(hex(removed))
        for j in positions(removed):missing[j]|=1<<c
    at_least=[regular,0,0,0,0,0]
    present=[allrows^m for m in missing]
    tip=[]
    for x,adj in enumerate(neighbours):
        options=0
        for y in positions(adj):
            allowed=present[x]
            for z in positions(adj^(1<<y)):allowed&=missing[z]
            options|=allowed
        tip.append(options)
    prefixes=[]
    for x,adj in enumerate(neighbours):
        opts=[(0,tip[x])]
        for y in positions(adj):
            opts.append((1<<y,present[x]&tip[y]))
            for z in positions(neighbours[y]&~(1<<x)):
                opts.append(((1<<y)|(1<<z),present[x]&present[y]&tip[z]))
        prefixes.append([(m,rows) for m,rows in opts if rows])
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
            # All six components survive as intervals. A final component end
            # lies at most two sites from an original end of the same component.
            for (a,ra),(b,rb) in product(prefixes[x],prefixes[y]):
                required=must|a|b
                if required&pair:continue
                rows=both&ra&rb
                if rows:valid|=rows&possible(required)
        if valid:
            qualifying.append((w,valid))
            for n in range(5,0,-1):at_least[n]|=at_least[n-1]&valid
    candidates=list(positions(at_least[5]))
    from bridge_bound import possible as connected
    final=[];forests=0;witnesses=[]
    for i in candidates:
        sites={v for j,v in enumerate(vertices) if not masks[i]>>j&1}
        parts=ordered(sites)
        if not connected(parts,host,2):continue
        final.append(i)
        tips=[z for p in parts for z in (p[0],p[-1])]
        deletions=[(),*((v,) for v in tips),*combinations(tips,2)]
        deletions.extend((q[0],q[1]) for p in parts for q in (p,p[::-1]))
        for gone in deletions:
            forests+=1;required=sites-set(gone)
            forest=solve(host,required,5)
            if (forest['maximum'] or 0)>=192:
                witnesses.append(dict(carrier=hex(masks[i]),extra_omissions=gone,**forest))
                break
    return dict(carriers=len(masks),shape_counts=sizes,uncovered_other_shapes=exceptions,at_least_possible_bridges=[x.bit_count() for x in at_least],
                after_component_connectivity=len(final),carrier_masks_requiring_exact_joins=[hex(masks[i]) for i in final],
                exact_join_cases=forests,witnesses=witnesses)

def main():
    archive=json.loads(gzip.decompress((HERE.parent/'audit/five-carriers.json.gz').read_bytes()))
    data={}
    for name in ('0,32','512,169'):
        z=screen(archive[name]);data[name]=z
        save(HERE/'bridge-carriers.json',data)
        print(name,z['at_least_possible_bridges'],z['after_component_connectivity'],len(z['uncovered_other_shapes']),len(z['witnesses']),flush=True)

if __name__=='__main__':main()
