"""Check aligned archived witnesses and derive exact equality through shortened donors."""
from itertools import combinations
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
read=lambda p:json.loads(p.read_bytes())


def local_code(path):
    bits={}
    code=bytearray()
    for a,b in zip(path,path[1:]):
        step=a^b
        assert step.bit_count()==1
        if step not in bits:
            bits[step]=len(bits)
        code.append(bits[step])
    return bytes(code),bits


def archive_index(length,words,bank):
    entries={word:[] for word in words}
    for number,q in enumerate(bank):
        for flip,path in enumerate((q,q[::-1])):
            for start in range(len(path)-length+1):
                part=path[start:start+length]
                source_word,source=local_code(part)
                if source_word in words:
                    entries[source_word].append((number,flip,path,start,source))
    return entries


def archived(core,index):
    positions={}
    word,target=local_code(core)
    for number,flip,path,start,source in index[word]:
        assert len(source)==len(target)==8
        src=sorted(source,key=source.get)
        dst=sorted(target,key=target.get)
        axes={1<<b for b in range(9)}
        a,=axes-set(src)
        b,=axes-set(dst)
        transform=list(zip(src+[a],dst+[b]))
        def image(v):
            return core[0]^sum(b for a,b in transform if ((v^path[start])&a))
        placed=list(map(image,path))
        assert placed[start:start+len(core)]==core
        key=tuple(sorted(placed))
        positions.setdefault(key,dict(index=number,orientation=flip,start=start))
    return positions


def section(sites,core):
    ns={v:[w for b in range(8) if (w:=v^(1<<b)) in sites] for v in sites}
    if any(len(w)>2 for w in ns.values()):
        return None
    ends=[v for v,n in ns.items() if len(n)==1]
    assert all((v^w).bit_count()==1 for v,w in zip(core,core[1:]))
    if len(ends)!=2:
        return None
    path=[ends[0]]
    used=set(path)
    for v in path:
        for w in ns[v]:
            if w not in used:
                path.append(w)
                used.add(w)
    return path if used==sites else None


def occupancies(core):
    missing=[]
    selected=set(core)
    for v in range(256):
        if v in selected:
            continue
        contacts={v^(1<<b) for b in range(8)}&selected
        # A component disconnected from the window requires a site with no
        # contacts. This independently checks that there are none here.
        assert contacts
        if contacts in ({core[0]},{core[-1]}):
            missing.append(v)
    possibilities=[]
    for n in range(len(missing)+1):
        for xs in combinations(missing,n):
            path=section(selected|set(xs),core)
            if path:
                possibilities.append(path)
    return possibilities


def main():
    donors={v['donor_index']:v['path'] for v in read(M/'248-rooted-arm-capacity/parents.json')['rows']
            if v['donor_index'] in (30,49,59,69,73)}
    bank=[r['vertex_sequence'] for r in read(M.parent/'work/bank9.json')]
    archive=[min(local_code(q)[0],local_code(q[::-1])[0]) for q in bank]
    assert len(set(archive))==len(archive)==131
    decisions=read(HERE/'equality.json')
    rows={}
    indexed={n:archive_index(n+1,{local_code(p[j:j+n+1])[0] for p in donors.values()
            for j in range(len(p)-n)},bank) for n in (95,96)}
    for d,path in donors.items():
        for length in (96,95):
            for j in range(len(path)-length):
                core=path[j:j+length+1]
                poses=archived(core,indexed[length])
                native=occupancies(core)
                key=f'{d}-{j}-{length}'
                closed=decisions.get(key+('-internal' if length==96 else '-native'),{})
                if closed:
                    expected={tuple(sorted(v.items())) for v in poses.values()}
                    assert expected=={tuple(sorted(v.items())) for v in closed['archive_placements']}
                extensions=[]
                for p in native:
                    if len(p)==len(core):
                        continue
                    word=local_code(p)[0]
                    refs=[r for r,q in donors.items() if word in (local_code(q)[0],local_code(q[::-1])[0])]
                    assert len(refs)==1
                    extensions.append(refs[0])
                records=sorted({r['index'] for r in poses.values()})
                terminal=[r for r in poses.values() if r['start'] in (0,192-len(core))]
                native_exact=[r for p,r in poses.items() if {v for v in p if v<256}==set(core)]
                out=dict(archived_placements=len(poses),archived_record_ids=records,
                         terminal_placements=len(terminal),exact_native_placements=native_exact,
                         possible_grown_native_components=extensions)
                if closed.get('status')=='catalogue_complete':
                    out['complete_191_catalogue']=True
                    out['equality_proof']=closed['proof']
                    if length==96:
                        assert len(poses)==len(terminal)==5
                    else:
                        out['forced_completion_to_full_donor']=not native_exact
                        assert all(decisions[f'{e}-0-96-internal']['status']=='catalogue_complete'
                                   for e in extensions)
                rows[key]=out
    recorded={v for d in donors for v in rows[f'{d}-0-96']['archived_record_ids']}
    assert recorded==set(range(25))
    (HERE/'attainment.json').write_text(json.dumps(rows,separators=(',',':'))+'\n',encoding='utf-8')
    print('Verified all 191-edge placements through all 15 windows, and all native facet occupancies.')
    for k,r in rows.items():
        if r.get('complete_191_catalogue'):
            print(k,r['archived_placements'],r.get('forced_completion_to_full_donor'),flush=True)


if __name__=='__main__':
    main()
