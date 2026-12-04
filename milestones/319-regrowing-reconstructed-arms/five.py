"""Direct cube-graph reconstruction of the five-dimensional move component."""
from itertools import combinations
from collections import Counter
import json,gzip
from regrow import HERE,encode,decode
def induced(p):
    return all((x^y).bit_count()==1 if i==j+1 else (x^y).bit_count()>=2
               for i,x in enumerate(p) for j,y in enumerate(p[:i]))
def main():
    floor=11
    seed=json.loads((HERE.parent/'314-releasing-an-arm-vertex/search/five-0-46-port.json').read_bytes())['improvements'][-1]['vertices']
    seen={encode(seed)};queue=[seed]
    for p in queue:
        def add(q):
            k=encode(q)
            if k not in seen:seen.add(k);queue.append(q)
        if len(p)>floor+1:add(p[1:]);add(p[:-1])
        for bit in range(5):
            for new in ([p[0]^(1<<bit)]+p,p+[p[-1]^(1<<bit)]):
                if induced(new):add(new)
        for i in range(1,len(p)-1):
            for a,b in combinations(range(5),2):
                mask=(1<<a)|(1<<b)
                out=p[:i+1]+[x^mask if ((x^p[i])&mask).bit_count()==1 else x for x in p[i+1:]]
                if induced(out):add(out)
    native={line.split()[2] for line in gzip.decompress((HERE/f'five-floor{floor}-limit5000.txt.gz').read_bytes()).decode().splitlines()}
    assert native==seen
    counts=dict(Counter(map(len,seen)));(HERE/'five-literal.json').write_text(json.dumps(counts)+'\n');print(counts)
if __name__=='__main__':main()
