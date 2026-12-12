"""Join archived opposite-facet intervals at freely chosen native component tips."""
from collections import defaultdict, Counter
from itertools import permutations, product, groupby
from placements import opposite_sources,checked
from census34 import HERE,PRIOR,read,save,mask,vertices,N
import sys


def far_components():
    out={}
    for f,labels in opposite_sources().items():
        unseen=f
        while unseen:
            seed=(unseen&-unseen).bit_length()-1
            connected=1<<seed;front=connected
            while front:
                v=(front&-front).bit_length()-1
                fresh=N[v]&unseen&~connected
                front=(front^(1<<v))|fresh;connected|=fresh
            unseen^=connected
            ends=[v for v in vertices(connected) if (N[v]&connected).bit_count()<=1]
            p=[min(ends)];left=connected^(1<<p[0])
            while left:
                w=N[p[-1]]&left
                assert w.bit_count()==1
                p.append(w.bit_length()-1);left^=w
            out.setdefault(tuple(p),labels[0])
    return out


def options(arms,components):
    near={v for p in arms for v in p}
    tips={v for p in arms for v in (p[0],p[-1])}
    B=defaultdict(dict);T=defaultdict(dict)
    for p,source in components.items():
        for i,a in enumerate(p):
            if a not in tips:continue
            for step in (1,-1):
                arc=[a]
                T[a][tuple(arc)]=source
                j=i+step
                while 0<=j<len(p):
                    u=p[j]
                    if u in near:
                        if u in tips:
                            B[(a,u)][tuple(arc+[u])]=source
                        break
                    arc.append(u)
                    T[a][tuple(arc)]=source
                    j+=step
    def records(d):
        rows=[]
        for p,source in d.items():
            m=mask(p);closed=m
            for u in p:closed|=N[u]
            rows.append((len(p),m,closed,p,source))
        return sorted(rows,reverse=True)
    return {k:records(v) for k,v in B.items()},{k:records(v) for k,v in T.items()}


def recombine(arms,B,T,threshold):
    vacant=(0,0,0,(),None)
    best=threshold;answer=None;count=Counter()
    n=sum(map(len,arms));target=best+1-n
    for order in permutations(range(4)):
        if order>order[::-1]:continue
        for signs in product((1,-1),repeat=4):
            native=[arms[j][::s] for j,s in zip(order,signs)]
            bridges=[B.get((a[-1],b[0]),[]) for a,b in zip(native,native[1:])]
            if not all(bridges):continue
            tails=[T.get(a,[])+([vacant] if i<2 else []) for a,i in
                   ((native[0][0],order[0]),(native[-1][-1],order[-1]))]
            if not all(tails):continue
            options=bridges+tails
            bound=[sum(choices[0][0] for choices in options[k:]) for k in range(6)]
            def take(k,chosen,used,size):
                nonlocal best,answer,target
                count['nodes']+=1
                for rec in options[k]:
                    length,m,closed,p,source=rec
                    if size+length+bound[k+1]<target:break
                    if m&used:continue
                    if k<4:
                        take(k+1,chosen+[rec],used|closed,size+length)
                    else:
                        far=chosen+[rec]
                        score=n+size+length-1
                        if score>=best:
                            best=score;target=score+2-n
                            runs=[list(v+256 for v in reversed(far[3][3]))]
                            for j,s in enumerate(native):
                                runs.append(s)
                                if j<3:runs.append([v+256 for v in far[j][3]])
                            runs.append([v+256 for v in far[4][3]])
                            seq=[v for run in runs for v in run]
                            checked(seq)
                            assert len(seq)==best+1
                            answer=dict(edges=best,vertices=seq,native_order=order,orientations=signs,
                                bridge_sources=[x[4] for x in far[:3]],tail_sources=[x[4] for x in far[3:]])
                        break
            take(0,[],0,0)
    return answer,count


def main():
    components=far_components()
    squares='--squares' in sys.argv
    if squares:
        for r in read(HERE/'detours.json.gz'):
            for order in r['orders']:
                for far,words in groupby(order,lambda v:v>=256):
                    if not far:continue
                    word=tuple(v-256 for v in words)
                    key=min(word,word[::-1]);components.setdefault(key,f"detour {r['archive']} / {r['index34']}")
        for p,source in tuple(components.items()):
            m=mask(p)
            for k in range(1,len(p)-1):
                u=p[k-1]^p[k]^p[k+1]
                if m>>u&1 or (m&N[u]).bit_count()!=2:continue
                q=p[:k]+(u,)+p[k+1:]
                components.setdefault(q,f'{source} square {p[k]+256} to {u+256}')
    print('unique opposite components',len(components),flush=True)
    q=read(HERE/'paths-34.json.gz');a,b=read(PRIOR/'census.json')['fixed']
    short,=read(PRIOR/'maximum-18.json.gz')
    results=[]
    all_tips='--all-tips' in sys.argv
    selected=(2616,2614,1621,1654,2641,2643,1645,1652)
    if all_tips:
        selected=[i for i,p in enumerate(q) if (p[0],p[-1]) in ((26,82),(82,122))]
    libraries={}
    for i in selected:
        arms=[[42]+a,b,short,q[i]]
        tips=q[i][0],q[i][-1]
        if tips not in libraries:libraries[tips]=options(arms[:3]+[tips],components)
        interior=mask(q[i][1:-1])
        B,T=({key:[r for r in rows if not r[1]&interior] for key,rows in lib.items()}
             for lib in libraries[tips])
        threshold=188 if all_tips else (181 if i in (2616,2614,1621,1654) else 189)
        answer,count=recombine(arms,B,T,threshold)
        results.append(dict(index34=i,unique_components=len(components),bridge_options=sum(map(len,B.values())),
                       tail_options=sum(map(len,T.values())),threshold=threshold,nodes=count['nodes'],witness=answer))
        if answer:print(i,answer['edges'],flush=True)
    fname='all-same-tip-intervals' if all_tips else ('square-intervals' if squares else 'archive-intervals')
    save(HERE/(fname+'.json.gz'),results)


if __name__=='__main__':main()
