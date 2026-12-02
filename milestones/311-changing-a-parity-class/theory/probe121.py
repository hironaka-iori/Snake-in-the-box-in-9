"""Bound the missing six-dimensional section after fixing a second dense chart."""
import json
import sys
from sections import HERE, Q6, Q7, LOW64, NEAR, compressed, possible_sections, seven_cube_templates
from layers61 import Cube, sites


def four_cube_capacities():
    q=Cube(4);values=bytearray(1<<16)
    for m in range(1,1<<16):
        if m.bit_count()<=8 and all((m&sum(1<<(v^(1<<j)) for j in range(4))).bit_count()<=2 for v in sites(m)) and q.forest(m):
            values[m]=m.bit_count()
        else:values[m]=max(values[m^(1<<v)] for v in sites(m))
    return values


def can_fill(a,j,b,occupied,cap):
    known=compressed(a,j,b)
    fixed=compressed(occupied,j,b);need=60-fixed.bit_count()
    lower_tight=compressed(Q7.degree_two(a),j,1-b)
    fixed_tight=Q6.degree_two(fixed)
    meets=known&fixed
    for v in sites(meets):
        if NEAR[v]&fixed:fixed_tight|=1<<v
    allowed=LOW64&~(lower_tight|fixed_tight)
    if allowed.bit_count()<need:return False
    return sum(cap[(allowed>>(16*h))&65535] for h in range(4))>=need


def main():
    first,count=map(int,sys.argv[1:3])
    all_rows=json.loads((HERE/"layers61.json").read_bytes())["rows"]
    templates=seven_cube_templates();cap=four_cube_capacities();results=[]
    for i in range(first,min(first+count,len(all_rows))):
        a=int(all_rows[i]["mask"]);sections=[]
        for j in range(7):
            for b in range(2):
                options=possible_sections(a,j,b,templates)
                remain=sum(can_fill(a,j,b,m,cap) for m in options)
                sections.append([j,b,len(options),remain])
        results.append(dict(index=i,sections=sections))
        print(i,sum(s[2] for s in sections),sum(s[3] for s in sections),flush=True)
    (HERE/f"probe121-{first}-{len(results)}.json").write_text(json.dumps(results,separators=(",",":"))+"\n")


if __name__=="__main__":main()
