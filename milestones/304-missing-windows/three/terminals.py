"""Compute Carlson's longest terminal matches to each of the eight outside donors."""
from pathlib import Path
from free_bridge import HERE,old,save,steps


def best(target, donor, dim):
    longest=0
    matches=[]
    left=steps(target)
    for end in range(len(donor)):
        for direction in (-1,1):
            q=donor[end::-1] if direction==-1 else donor[end:]
            mapping={};taken=set();length=0
            for source,image in zip(steps(q),left):
                if source in mapping:
                    if mapping[source]!=image:break
                elif image in taken:break
                else:mapping[source]=image;taken.add(image)
                length+=1
            if length<longest:continue
            if length>longest:longest=length;matches=[]
            free=iter(sorted(set(range(dim))-taken))
            perm=[mapping[i] if i in mapping else next(free) for i in range(dim)]
            def image(x):
                return sum(1<<perm[j] for j in range(dim) if x>>j&1)
            shift=image(q[0])^target[0]
            assert [image(x)^shift for x in q[:length+1]]==target[:length+1]
            matches.append(dict(start=end,direction=direction,axes=perm,shift=shift))
    return dict(longest=longest,matches=matches,oriented_donor_starts=2*len(donor))


def main():
    target=old.read(HERE.parents[1]/"298-facet-reconstruction/conclusions.json")["q8_control"]["path"]
    donors={r["donor_index"]:r["path"] for r in old.read(HERE.parents[1]/"248-rooted-arm-capacity/parents.json")["rows"]
            if r["edges"]==96 and r["donor_index"] not in (15,16,17)}
    old.valid(target,8)
    tables=[]
    for q in (target,target[::-1]):tables.append({i:best(q,p,8) for i,p in donors.items()})
    left,right=[max(t["longest"] for t in d.values()) for d in tables]
    cut=len(target)-1-right
    save(HERE/"q8-terminal-matches.json",dict(target=target,longest_initial=left,longest_final=right,
         minimum_bridge=cut-left,shortest_bridge_vertices=target[left:cut+1],initial=tables[0],final=tables[1]))
    print("Longest terminal matches",left,right,"minimum free interior bridge",cut-left)


if __name__=="__main__":main()
