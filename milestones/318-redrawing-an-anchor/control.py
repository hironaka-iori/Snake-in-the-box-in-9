"""Compare every short placement with a catalogue of actual target paths."""
def independent(donor,n):
    paths=[]
    def extend(q):
        if len(q)==len(donor)+2:
            paths.append(tuple(q))
            return
        for axis in range(n):
            v=q[-1]^(1<<axis)
            if all((v^w).bit_count()>=2 for w in q[:-1]):
                extend(q+[v])
    extend([0])
    catalogue=set()
    for q in paths:
        for origin in range(1<<n):
            for phase in range(2):
                anchors=tuple(v^origin for v in q[phase::2])
                for free in range(len(anchors)):
                    catalogue.add((phase,free,anchors[:free]+anchors[free+1:]))
    count=0
    for bit in range(n):
        for l in range(len(donor)):
            for r in range(l,len(donor)):
                lifted=donor[:l+1]+[v^(1<<bit) for v in donor[l:r+1]]+donor[r:]
                for phase in range(2):
                    anchors=tuple(lifted[phase::2])
                    count+=any((phase,i,anchors[:i]+anchors[i+1:]) in catalogue for i in range(len(anchors)))
    return count
