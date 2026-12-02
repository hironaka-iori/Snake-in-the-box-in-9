"""List all possible dense cross-sections above a fixed 61-site lower layer."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
import json
from layers61 import HERE, MILESTONES, Cube, sites

Q6=Cube(6);Q7=Cube(7)
LOW64=(1<<64)-1
NEAR=[sum(1<<(v^(1<<i)) for i in range(6)) for v in range(64)]


def seven_cube_templates():
    row=json.loads((MILESTONES/"308-rebuilding-two-arms"/"theory"/"saturated.json").read_bytes())["7"]["orbits"]
    masks=set().union(*(Q7.orbit(int(x["mask"])) for x in row))
    out=defaultdict(list)
    for m in masks:out[m&LOW64].append(m>>64)
    return out


def compressed(mask,j,b):
    low=(1<<j)-1
    return sum(1<<((x&low)|((x>>(j+1))<<j)) for x in sites(mask) if x>>j&1==b)


@lru_cache(None)
def embed_bit(j,b,x):
    low=(1<<j)-1
    return 1<<((x&low)|((x&~low)<<1)|(b<<j))


def valid_section_mask(known,mask):
    occupied=known|(mask<<64)
    return not(Q6.degree_two(mask)&known) and Q7.forest(occupied)


def possible_sections(a,j,b,templates):
    known=compressed(a,j,b)
    # The tight lower vertices include neighbours outside this section.
    forbidden=compressed(Q7.degree_two(a),j,b)
    upper_size=61-known.bit_count()
    options=set()
    for v,partners in templates.items():
        first_out=(known&~v).bit_count()
        if first_out>1:continue
        for w in partners:
            forced=w&forbidden
            for add in ([0]+[1<<y for y in sites(LOW64&~(w|forbidden))] if not first_out else [0]):
                holes=32+bool(add)-upper_size
                if forced.bit_count()>holes:continue
                touches=NEAR[add.bit_length()-1]&w if add else 0
                allowed=2-int(bool(add&known))
                free_contacts=touches&~forced
                for n in range(min(allowed,free_contacts.bit_count())+1):
                    for saved in combinations(sites(free_contacts),n):
                        kept=sum(1<<s for s in saved)
                        removed=forced|(touches^kept)
                        left=holes-removed.bit_count()
                        if left<0:continue
                        if (Q6.degree_two((w^removed)|add)&known).bit_count()>3*left:
                            continue
                        for extra in combinations(sites(w&~(removed|kept)),left):
                            candidate=((w^removed)^sum(1<<s for s in extra))|add
                            if candidate in options:continue
                            if add and any((NEAR[x]&candidate).bit_count()>2 for x in sites(touches&candidate)):
                                continue
                            if valid_section_mask(known,candidate):options.add(candidate)
    return [sum(embed_bit(j,b,x) for x in sites(m)) for m in options]
