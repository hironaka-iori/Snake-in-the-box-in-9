"""Enumerate all coordinate faces of the actual near-record paths and coil."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import gzip
import json
from math import comb
from pathlib import Path

HERE=Path(__file__).resolve().parent
M=HERE.parents[2]
ROOT=M.parent

def load(path):
    return json.loads(path.read_bytes())

def increment(counts,name,value):
    counts[name][value]+=1

def groups():
    parents=M/'248-rooted-arm-capacity/parents.json'
    records=ROOT/'work/bank9.json'
    coils=M/'243-coil-opening/coil9.json'
    bank=M/'267-fixed-arm-extensions/donor-paths.json.gz'
    history=M/'270-optimal-seven-dimensional-arms/uga270.json'
    def path(word):
        seq=[0]
        for a in word:seq.append(seq[-1]^(1<<a))
        return seq
    def canonical(q):
        word=bytes((a^b).bit_length()-1 for a,b in zip(q,q[1:]))
        def norm(w):
            labels={}
            return bytes(labels.setdefault(a,len(labels)) for a in w)
        return min(norm(word),norm(word[::-1]))
    rows=[('parents248',8,r['edges'],str(r['donor_index']),False,r['path']) for r in load(parents)['rows']]
    for i,(hexword,_) in enumerate(json.loads(gzip.decompress(bank.read_bytes()))):
        word=bytes.fromhex(hexword)
        if len(word)>=96:rows.append(('bank267',8,len(word),str(i),False,path(word)))
    seen=set()
    historical=load(history)['paths']
    for i,r in historical.items():
        if r['canonical'] in seen:continue
        seen.add(r['canonical'])
        rows.append(('historical270',8,97,i,False,path(map(int,r['word']))))
    rows += [('records',9,191,str(i),False,r['vertex_sequence']) for i,r in enumerate(load(records))]
    coil=load(coils)['q9_rows'][0]
    assert coil['length']==192 and len(coil['vertices'])==192 and (coil['vertices'][-1]^coil['vertices'][0]).bit_count()==1
    rows += [('published',9,192,'coil',True,coil['vertices'][:192])]
    spectra={group:{canonical(q) for g,n,L,i,c,q in rows if g==group} for group in ('parents248','bank267','historical270')}
    overlap={f'{a}-{b}':dict(Counter(map(len,spectra[a]&spectra[b]))) for a,b in combinations(spectra,2)}
    return rows,{str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest() for p in [parents,records,coils,bank,history]},overlap


def verify(q,n,coil):
    ix={v:i for i,v in enumerate(q)}
    assert len(ix)==len(q) and all(0<=v<1<<n for v in q)
    for i,v in enumerate(q):
        observed={ix[v^(1<<a)] for a in range(n) if v^(1<<a) in ix}
        expected={(i+j)%len(q) for j in [-1,1] if coil or 0<=i+j<len(q)}
        assert observed==expected

def profile(n,q,coil,d):
    maximum=1<<(d-1)
    hist=[0]*(maximum+1)
    dense=[{k:Counter() for k in ['component_counts','run_sizes','partitions','q5_axis_edge_counts']} for _ in range(2)]
    sample=[None,None]
    ambient=(1<<n)-1
    for axes in combinations(range(n),d):
        inside=sum(1<<a for a in axes);outside=ambient^inside
        counts=Counter(v&outside for v in q)
        hist[0]+=(1<<(n-d))-len(counts)
        for site,number in counts.items():
            assert number<=maximum
            hist[number]+=1
            gap=maximum-number
            if gap>1:continue
            starts=[];runs=[];is_inside=[v&outside==site for v in q]
            if all(is_inside):
                assert not coil
                starts=[0];runs=[len(q)]
            else:
                for j,on in enumerate(is_inside):
                    if on and ((not coil and j==0) or not is_inside[j-1]):
                        starts.append(j);t=1
                        while (coil or j+t<len(q)) and is_inside[(j+t)%len(q)]:t+=1
                        runs.append(t)
            assert sum(runs)==number
            counts_here=dense[gap]
            counts_here['component_counts'][len(runs)]+=1
            counts_here['run_sizes'].update(runs)
            signature=','.join(map(str,sorted(runs,reverse=True)))
            counts_here['partitions'][signature]+=1
            if d==5 and gap==0:
                directional=dict.fromkeys(axes,0)
                for j,t in zip(starts,runs):
                    for k in range(t-1):
                        direction=(q[(j+k)%len(q)]^q[(j+k+1)%len(q)]).bit_length()-1
                        directional[direction]+=1
                counts_here['q5_axis_edge_counts'][','.join(map(str,sorted(directional.values())))]+=1
            if sample[gap] is None:sample[gap]=dict(free_axes=axes,fixed_part=site,run_starts=starts,run_lengths=runs)
    assert sum(hist)==comb(n,d)*(1<<(n-d)) and sum(j*x for j,x in enumerate(hist))==len(q)*comb(n,d)
    return dict(histogram=hist,maximum=max(i for i,k in enumerate(hist) if k),dense=dense,first_examples=sample)

def main():
    data,hashes,overlap=groups();out={};summary={}
    for source,n,edges,i,cyclic,q in data:
        verify(q,n,cyclic);group=f'Q{n}-{source}-{edges}'
        totals=summary.setdefault(group,{});paths=out.setdefault(group,{})
        r=paths[i]={}
        for d in range(4,9):
            p=profile(n,q,cyclic,d);r[d]=p
            entry=totals.setdefault(d,dict(histogram=Counter(),maximum_per_witness=Counter(),saturated_face_count_per_witness=Counter(),
                one_short_face_count_per_witness=Counter(),dense=[{k:Counter() for k in obj} for obj in p['dense']]))
            entry['histogram'].update({k:v for k,v in enumerate(p['histogram']) if v})
            entry['maximum_per_witness'][p['maximum']]+=1
            entry['saturated_face_count_per_witness'][p['histogram'][-1]]+=1
            entry['one_short_face_count_per_witness'][p['histogram'][-2]]+=1
            for target,source in zip(entry['dense'],p['dense']):
                for k,v in source.items():target[k].update(v)
    output=dict(source_sha256=hashes,overlap_by_length=overlap,face_cap='2^(d-1)',dense_order=['saturated','one_short'],witnesses=out)
    (HERE/'per-witness.json.gz').write_bytes(gzip.compress((json.dumps(output,separators=(',',':'))+'\n').encode('ascii'),mtime=0))
    (HERE/'source-overlap.json').write_text(json.dumps(overlap,indent=2)+'\n',encoding='ascii')
    (HERE/'histograms.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='ascii')
    for group,dims in summary.items():
        print(group,[(d,dict(s['maximum_per_witness']),sum(s['saturated_face_count_per_witness'].values())-s['saturated_face_count_per_witness'][0]) for d,s in dims.items()])

if __name__=='__main__':main()
