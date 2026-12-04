"""Follow the eleven 96-edge reference snakes from the 98-edge snake as the floor drops."""
from array import array
from pathlib import Path
import gzip,json,sys
from lower import HERE,encode,checked,decode
import lower
def read(ledger,targets):
    # Parent and operation suffice to display every attaining route, including old-floor inheritance.
    parents=array('i');offsets=array('q');hits={};wanted={k:v for v,k in targets.items()}
    with gzip.open(ledger,'rb') as f:
        offset=0
        for i,line in enumerate(f):
            p,op,word=line.split();parents.append(int(p));offsets.append(offset);offset+=len(line)
            if len(word)==96 and word in wanted:hits[wanted[word]]=i
        chains={}
        for name,node in hits.items():
            chain=[]
            while node>=0:chain.append(node);node=parents[node]
            chains[name]=list(reversed(chain))
        required=sorted(set(j for chain in chains.values() for j in chain))
        data={}
        for i in required:
            f.seek(offsets[i]);p,m,w=f.readline().split()
            data[i]=dict(index=i,parent=int(p),move=m.decode(),word=w.decode())
        return {name:[data[j] for j in path] for name,path in chains.items()}
def main(first,last,limit):
    bank=json.loads((HERE.parent/'248-rooted-arm-capacity/parents.json').read_bytes())['rows']
    targets={r['donor_index']:encode(r['path']).encode() for r in bank if r['edges']==96}
    assert len(targets)==11
    depths=[];reached={};traces={}
    for floor in range(first,last-1,-1):
        p=HERE/f'eight-floor{floor}-incremental.json'
        if floor==first:p=HERE/f'eight-floor{floor}-limit10000.json'
        elif not p.exists():lower.main(str(prev),limit)
        d=json.loads(p.read_bytes())
        routes=read(p.with_suffix('.txt.gz'),targets)
        for name,chain in routes.items():
            if name in reached:continue
            reached[name]=floor;traces[name]=chain
        depths.append(dict(floor=floor,states=sum(d['counts'].values()),complete=not d['capped'],donors=sorted(routes),occupancies=d['counts']))
        print(depths[-1],flush=True)
        result=dict(roots='Carlson 98, donor index 20',by_floor=depths,highest_attained_floor=reached,unreached=sorted(targets.keys()-reached.keys()),attaining_chains=traces)
        (HERE/'eight-reference-thresholds.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
        if d['capped'] or len(reached)==len(targets):break
        prev=p
if __name__=='__main__':main(*map(int,sys.argv[1:]))
