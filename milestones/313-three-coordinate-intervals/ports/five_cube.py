"""Count the small-cube port constructions from a complete induced-path list."""
from ports import HERE,small
import json
def main():
    banks={e:small(5,e) for e in (4,5)}
    ends={q[-1] for bank in banks.values() for q in bank}
    by_end={y:[] for y in ends};q=[0];adj=[sum(1<<(x^(1<<b)) for b in range(5)) for x in range(32)];total=0
    def go(block):
        nonlocal total
        x=q[-1];total+=1
        if x in ends:by_end[x].append(tuple(q))
        nexts=adj[x]&~block
        while nexts:
            bit=nexts&-nexts;nexts^=bit;q.append(bit.bit_length()-1)
            go(block|adj[x]|(1<<x));q.pop()
    go(0)
    count={}
    for e,bank in banks.items():
        sums=[0,0,0];largest=[-1]*3
        for d in bank:
            for q in by_end[d[-1]]:
                pos={v:i for i,v in enumerate(q)}
                for l in range(len(d)-2):
                    if tuple(d[:l+1])!=q[:l+1]:break
                    for r in range(l+2,len(d)):
                        if tuple(d[r:])!=q[len(q)-len(d)+r:]:continue
                        for mask in range(32):
                            if mask.bit_count()!=2:continue
                            j=pos.get(d[l]^mask,-1);right=len(q)-len(d)+r
                            if j<l+2 or right<j+r-l+2:continue
                            mid=tuple(v^mask for v in d[l:r+1])
                            if q[j:j+len(mid)]!=mid:continue
                            k=int(j-l>2)+int(right-j-r+l>2)
                            sums[k]+=1;largest[k]=max(largest[k],len(q)-1)
        source=json.loads((HERE/f'ports-small-5-{e}-0-100-w2-cap100000.json').read_bytes())
        assert sum(sums)==source['totals']['solutions'] and largest==[v['edges'] if v else -1 for v in source['best']]
        count[e]=dict(solutions_by_number_of_nongeodesic_connectors=sums,maxima=largest)
    (HERE/'five-cube-graph-enumeration.json').write_text(json.dumps(dict(rooted_induced_paths=total,checks=count),separators=(',',':'))+'\n')
    print(total,count)
if __name__=='__main__':main()
