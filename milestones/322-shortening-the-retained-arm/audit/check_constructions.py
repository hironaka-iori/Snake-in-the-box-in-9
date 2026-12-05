"""Check the saved Q9 paths and identify each attained 191-edge shape and labelled archive placement."""
from collections import Counter
from pathlib import Path
import json
import re
from rejoin import HERE, M, source, check


def signature(p):
    def orient(q):
        moves=[v^w for v,w in zip(q,q[1:])]
        mapping={a:i for i,a in enumerate(dict.fromkeys(moves))}
        return bytes(mapping[a] for a in moves)
    return min(orient(p),orient(p[::-1]))


def native_runs(path,axis):
    chunks=[]
    start=0
    for i in range(1,len(path)+1):
        if i==len(path) or ((path[i]^path[start])>>axis)&1:
            chunks.append((start,i-1))
            start=i
    return chunks


def facts(path,axis,start,ell):
    chunks=native_runs(path,axis)
    j,= [i for i,(a,b) in enumerate(chunks) if a<=start<=start+ell<=b]
    r=sum(i!=j and i%2==j%2 for i in range(1,len(chunks)-1))
    return len(chunks)-1,r


def prefix_location(p,length,donors,banks):
    expected=signature(p)
    for d,donor in donors.items():
        for i in range(len(donor)-length):
            if signature(donor[i:i+length+1])==expected:
                return dict(bank='eight',id=d,start=i)
    for name,bank in banks.items():
        for number,q in enumerate(bank):
            for a in range(9):
                for lo,hi in native_runs(q,a):
                    for i in range(lo,hi-length+1):
                        if signature(q[i:i+length+1])==expected:
                            return dict(bank=name,id=number,axis=a,start=i)
    raise AssertionError('opposite prefix absent from the input library')


def archive_with_boundary(native,release,prefix,banks):
    length=len(native)-1-release
    wanted={}
    for i in range(release+1):
        wanted.setdefault(signature(native[i:i+length+1]),[]).append(i)
    answer={}
    for bank,paths in banks.items():
        examples=[]
        for ix,p in enumerate(paths):
            for orient,q in enumerate((p,p[::-1])):
                for axis in range(9):
                    pieces=native_runs(q,axis)
                    for j,((a,b),(c,d)) in enumerate(zip(pieces,pieces[1:])):
                        if b-a<length or d-c<prefix:
                            continue
                        offsets=wanted.get(signature(q[b-length:b+1]),[])
                        through=any(k!=j and k%2==j%2 for k in range(1,len(pieces)-1))
                        for k in offsets:
                            examples.append(dict(id=ix,axis=axis,orientation=orient,start=b-length,native_offset=k,
                                                 through=through,crossings=len(pieces)-1))
        answer[bank]=dict(ids=sorted({r['id'] for r in examples}),placements=examples,
                          through_ids=sorted({r['id'] for r in examples if r['through']}))
    return answer


def main():
    read=lambda f:json.loads(f.read_bytes())
    donors={r['donor_index']:r['path'] for r in read(M/'248-rooted-arm-capacity/parents.json')['rows']}
    banks={s:source(s,0,c)[2] for s,c in (('records',131),('near190',1042))}
    records={signature(p):i for i,p in enumerate(banks['records'])}
    assert len(records)==131
    census={}
    for name,table in read(HERE/'archive-intervals.json').items():
        bank=banks[name]
        examined=set()
        for donor,entries in table['donors'].items():
            for key,example in entries.items():
                p=bank[example['source']]
                ell=example['edges']
                i,j=example['path_offset'],example['donor_offset']
                k,r=facts(p,example['axis'],i,ell)
                assert k==example['crossings'] and r==example['through']
                assert (k if key.startswith('crossings') else r)>=int(re.search(r'\d+',key).group())
                other=donors[int(donor)][j:j+ell+1]
                assert signature(other)==signature(p[i:i+ell+1])
                examined.add(example['source'])
        for key,example in table['longest_runs'].items():
            p=bank[example['source']]
            i,ell=example['start'],example['edges']
            assert (i,i+ell) in native_runs(p,example['axis'])
            k,r=facts(p,example['axis'],i,ell)
            assert (k if key.startswith('crossings') else r)>=int(re.search(r'\d+',key).group())
            examined.add(example['source'])
        for i in examined:
            check(bank[i])
        census[name]=dict(checked_sources=len(examined),donor_extrema=sum(map(len,table['donors'].values())),
                          global_extrema=len(table['longest_runs']))
    result={}
    for file in sorted(HERE.glob('core-*.json')):
        row=read(file)
        probes=[x for x in row.values() if isinstance(x,dict) and 'counts' in x]
        entry=dict(orientations=len(probes),complete=sum(x['status']=='complete' for x in probes),
                   labelled_prefixes=sum(x['counts'].get('cores',0) for x in probes),
                   recursion_states=sum(x['counts'].get('free_nodes',0) for x in probes))
        if 'witness' in row:
            p=row['witness']
            check(p)
            entry.update(witness_edges=len(p)-1,archive_id=records.get(signature(p)),
                         facet_run_edges=[b-a for a,b in native_runs(p,8)])
            assert len(p)-1==row['best']
            _,num,axis,part=row['input'].split('-')
            src=banks['near190'][int(num)]
            lo,hi=native_runs(src,int(axis))[int(part)]
            low=(1<<int(axis))-1
            original=[(x&low)|((x>>1)&~low) for x in src[lo:hi+1]]
            target=len(original)-row['trim']
            placements=[]
            for offset in range(row['trim']+1):
                portion=original[offset:offset+target]
                for q in (p,p[::-1]):
                    for i in range(len(p)-target-row['prefix']):
                        native=q[i:i+target]
                        far=q[i+target:i+target+row['prefix']+1]
                        if native not in (portion,portion[::-1]) or native[-1]^far[0]!=256 or min(far)<256:
                            continue
                        ref=prefix_location(far,row['prefix'],donors,banks)
                        placements.append(dict(native_offset=offset,prefix_source=ref))
            assert placements
            entry['literal_placements']=placements
        if row.get('all_191'):
            entry['archive_ids']=row['archive_records']
            mask_set=set()
            ids=set()
            for placement in row.get('labelled_191',[]):
                path=placement['path']
                sites=tuple(sorted(path))
                check(path)
                assert len(path)==192 and sites not in mask_set
                mask_set.add(sites)
                index=records.get(signature(path))
                assert index==placement['archive_id']
                if index is not None:
                    ids.add(index)
            if row.get('labelled_191'):
                assert ids==set(entry['archive_ids'])
                entry['labelled_191']=len(mask_set)
            for path in row['new_191'].values():
                check(path)
                assert len(path)==192 and signature(path) not in records
        result[file.name]=entry
    out=dict(source_checks=census,rebuilds=result)
    native=banks['near190'][895][103:191]
    out['archive_boundaries']={f'{release}-{prefix}':archive_with_boundary(native,release,prefix,banks)
                               for release,prefix in ((0,48),(1,38),(2,56),(3,40))}
    for key,entry in result.items():
        if entry.get('archive_ids') is None or entry['complete']!=entry['orientations']:
            continue
        row=read(HERE/key)
        demand=f"{row['trim']}-{row['prefix']}"
        if demand in out['archive_boundaries']:
            assert entry['archive_ids']==out['archive_boundaries'][demand]['records']['ids']
    (HERE/'constructive-audit.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(len(result),'rebuilding files;',sum('witness_edges' in x for x in result.values()),'checked attaining paths')


if __name__=='__main__':
    main()
