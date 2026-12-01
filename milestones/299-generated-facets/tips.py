"""Count legal next vertices at both ends of the Q8 control and the archived Q9 paths."""
import csv
import io
from collections import Counter
from zipfile import ZipFile
from extensions import shape
from recombine import HERE,PREV,read,save,valid


def ports(path,dimension):
    occupied=set(path)
    nearby=lambda v:{v^(1<<j) for j in range(dimension)}
    return [sorted(v for v in nearby(tip)-occupied if nearby(v)&occupied=={tip}) for tip in (path[0],path[-1])]


def main():
    control=read(PREV.parent/"conclusions.json")["q8_control"]["path"]
    centre=control[1:-1]
    left,right=ports(centre,8)
    assert control[0] in left and control[-1] in right
    for u in left:
        for v in right:valid([u]+centre+[v],8)
    root=HERE.parents[1]
    with ZipFile(root/"work/record_snakes.csv.zip") as z:
        rows=csv.DictReader(io.StringIO(z.read("snakes_dim9_190.csv").decode()))
        donors=[list(map(int,r["vertices"].split())) for r in rows]
    archived={shape(q) for q in donors}
    assert len(archived)==len(donors)==1042
    hist=Counter();outcomes=set()
    for q in donors:
        l,r=ports(q,9)
        for v in l:outcomes.add(shape([v]+q))
        for v in r:outcomes.add(shape(q+[v]))
        hist[tuple(sorted((len(l),len(r))))]+=1
        for a in l:
            for b in r:
                s=[a]+q+[b];valid(s,9)
                save(HERE/"longer-snake.json",dict(edges=len(s)-1,path=s))
    records=[r["vertex_sequence"] for r in read(root/"work/bank9.json")]
    record_shapes=set(map(shape,records))
    windows={shape(t) for p in records for t in (p[:-1],p[1:])}
    save(HERE/"tips.json",dict(q8_central_96=dict(path=centre,left=left,right=right,paired=len(left)*len(right)),
        q9_190_tip_counts=[dict(available=list(k),paths=v) for k,v in sorted(hist.items())],
        extended_191=len(outcomes),extended_outside_archive_191=len(outcomes-record_shapes),
        archived_191_reached=len(outcomes&record_shapes),terminal_190_shapes=len(windows),
        terminal_190_outside_archive=len(windows-archived)))
    print("Q8",left,right,"Q9",hist,"resulting 191 shapes",len(outcomes),flush=True)


if __name__=="__main__":
    main()
