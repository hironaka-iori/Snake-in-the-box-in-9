"""Find the donor windows retained by 190- and 191-edge archive paths with prescribed returns."""
from collections import defaultdict
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
sys.path.insert(0,str(M/'312-lifting-a-donor-interval/lifts'))
from four_more import source


def word(path):
    return [(a^b).bit_length()-1 for a,b in zip(path,path[1:])]


def previous(word):
    last={}
    res=[]
    for i,x in enumerate(word):
        res.append(i-last[x] if x in last else 999)
        last[x]=i
    return res


def prefix(prev,j,n):
    return tuple(z if z<=i else 0 for i,z in enumerate(prev[j:j+n]))


def segments(path,axis):
    edges=word(path)
    joins=[i for i,x in enumerate(edges) if x==axis]
    stops=[-1,*joins,len(edges)]
    runs=[(a+1,b) for a,b in zip(stops,stops[1:])]
    details=[]
    for i,(a,b) in enumerate(runs):
        r=sum(j!=i and j%2==i%2 for j in range(1,len(runs)-1))
        for _ in range(a,b+1):
            details.append((a,b,len(joins),r))
    return details


def record(result,key,length,example):
    if length>result.get(key,{}).get('edges',0):
        result[key]=dict(edges=length,**example)


def main():
    refs=json.loads((M/'248-rooted-arm-capacity/parents.json').read_bytes())['rows']
    labelled={r['donor_index']:r['path'] for r in refs if r['edges']>=96}
    signatures=defaultdict(list)
    width=18
    for d,p in labelled.items():
        for rev in (0,1):
            w=word(p[::-1] if rev else p)
            prior=previous(w)
            for a in range(len(w)-width+1):
                signatures[prefix(prior,a,width)].append((d,rev,a,prior))
    data={}
    for bank,count in (('records',131),('near190',1042)):
        archive=source(bank,0,count)[2]
        result={str(d):{} for d in labelled}
        global_runs={}
        for ix,p in enumerate(archive):
            prior=previous(word(p))
            seg=[segments(p,axis) for axis in range(9)]
            for a in range(len(p)-width):
                for axis in range(9):
                    b,end,k,r=seg[axis][a]
                    if a==b:
                        ex=dict(source=ix,start=a,axis=axis,crossings=k,through=r)
                        for n in range(3,min(k,8)+1):
                            record(global_runs,'crossings'+str(n),end-a,ex)
                        for n in range(1,min(r,3)+1):
                            record(global_runs,'through'+str(n),end-a,ex)
                sig=prefix(prior,a,width)
                for d,rev,start,donor in signatures.get(sig,()):
                    n=width
                    maxlen=min(len(prior)-a,len(donor)-start)
                    while n<maxlen:
                        u,v=prior[a+n],donor[start+n]
                        if u!=v and min(u,v)<=n:
                            break
                        n+=1
                    for axis,s in enumerate(seg):
                        b,end,k,r=s[a]
                        ell=min(n,end-a)
                        if ell<width:
                            continue
                        offset=len(donor)-start-ell if rev else start
                        ex=dict(source=ix,path_offset=a,donor_offset=offset,axis=axis,reversed=rev,crossings=k,through=r)
                        for t in range(3,min(k,8)+1):
                            record(result[str(d)],'crossings'+str(t),ell,ex)
                        for t in range(1,min(r,3)+1):
                            record(result[str(d)],'through'+str(t),ell,ex)
        data[bank]=dict(sources=len(archive),donors=result,longest_runs=global_runs)
        print(bank,{k:v['edges'] for k,v in global_runs.items()},flush=True)
    (HERE/'archive-intervals.json').write_text(json.dumps(data,separators=(',',':'))+'\n')


if __name__=='__main__':
    main()
