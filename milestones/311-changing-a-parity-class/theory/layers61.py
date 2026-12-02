"""Classify the 61-vertex seven-cube layers under the full cube group."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
MILESTONES=HERE.parents[1]
sys.path.insert(0,str(MILESTONES/"308-rebuilding-two-arms"/"theory"))
sys.path.insert(0,str(MILESTONES/"310-recombining-missing-face-snakes"/"theory"))
from chart_orbits import quotient,stabiliser
from saturated import Cube

NEAR=[sum(1<<(x^(1<<j)) for j in range(7)) for x in range(128)]


def sites(mask):
    while mask:
        bit=mask&-mask;yield bit.bit_length()-1;mask^=bit


def valid_outsider(source,y):
    contact=source&NEAR[y]
    if contact.bit_count()>2:return False
    if any((source&NEAR[x]).bit_count()>1 for x in sites(contact)):return False
    if contact.bit_count()<2:return True
    start=contact&-contact;target=contact^start
    front=start; rest=source^start
    while front:
        p=front&-front;front^=p
        n=NEAR[p.bit_length()-1]&rest
        if n&target:return False
        rest^=n; front|=n
    return True


def rows(template,q):
    occupied=list(sites(template))
    output={template^(1<<i)^(1<<j)^(1<<k) for i,j,k in combinations(occupied,3)}
    for y in sites(q.full^template):
        neighbours=template&NEAR[y]
        for used in range(3):
            fixed=neighbours.bit_count()-used
            if fixed>4:continue
            for retain in combinations(sites(neighbours),used):
                mandatory=neighbours^sum(1<<v for v in retain)
                for extra in combinations(sites(template^neighbours),4-fixed):
                    kept=template^mandatory^sum(1<<v for v in extra)
                    if valid_outsider(kept,y):output.add(kept|(1<<y))
    return output


def main():
    q=Cube(7)
    theory=MILESTONES/"308-rebuilding-two-arms"/"theory"
    sat=json.loads((theory/"saturated.json").read_bytes())["7"]["orbits"]
    all_rows=[];weighted=0; summaries=[]
    for t,row in enumerate(sat):
        template=int(row["mask"]); all_masks=rows(template,q); before=len(all_masks)
        sizes=Counter(); classified=0
        for a,n in quotient(all_masks,stabiliser(q,template)):
            c=61-sum(q.edge_counts(a));sizes[c]+=n;classified+=n
            all_rows.append(dict(mask=str(a),parent=t,orbit=n*row["orbit"],components=c))
        assert classified==before
        weighted+=classified*row["orbit"]
        stats=dict(parent=t,per_template=before,components=dict(sorted(sizes.items())))
        summaries.append(stats);print(t,before,len(all_rows),flush=True)
    previous=json.loads((MILESTONES/"309-rebuilding-the-missing-face"/"dense"/"q7.json").read_bytes())
    assert weighted==previous["rows"][-1]["total"]==397775616
    check=Counter()
    for row in all_rows:check[row["components"]]+=row["orbit"]
    assert dict(check)=={int(k):v for k,v in previous["rows"][-1]["by_components"].items()}
    (HERE/"layers61.json").write_text(json.dumps(dict(labelled=weighted,orbits=len(all_rows),types=summaries,rows=all_rows),separators=(",",":"))+"\n")


if __name__=="__main__":main()
