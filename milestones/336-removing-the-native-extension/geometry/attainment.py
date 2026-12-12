"""Locate the 42-absent family in the 191 and 190 archives and verify its 189-edge witness."""
from itertools import combinations,groupby
from pathlib import Path
import json
import runpy

audit=runpy.run_path(str(Path(__file__).with_name('audit.py')))
HERE,R332,R334=(audit[k] for k in ('HERE','R332','R334'))


def main():
    population,_=audit['reconstruct']()
    labels={}
    for (ext,ends),ids in audit['classification']().items():
        for i in ids:
            r=audit['extend_core'](population[i],ext)
            labels[frozenset(r['native']|set(ends))]=i,r['pairs'][2:]
    assert len(labels)==968
    def classify(path):
        native=frozenset(v for v in path if v<256)
        if native not in labels:
            return None
        i,pairs=labels[native]
        parts=[list(g) for _,g in groupby(path,lambda v:v>>8)]
        returns={tuple(sorted((s[0],s[-1]))) for s in parts[1:-1] if s[0]<256}
        return i if set(pairs)<=returns else None
    case=R332.parent/'recombined-none-spliced-392-189.json'
    p=audit['read'](case)['vertices']
    assert len(p)==len(set(p))==190 and all(0<=v<512 for v in p)
    assert all(((x^y).bit_count()==1)==(j==i+1)
               for (i,x),(j,y) in combinations(enumerate(p),2))
    assert classify(p)==392
    _,b=audit['read'](R334.parent/'331-rebuilding-the-longer-return/census.json')['fixed']
    scan=runpy.run_path(str(R334/'near/scan.py'))
    archives=[]
    for kind in ('191','190'):
        total=placements=unextended=0
        matches=[]
        for source,path in enumerate(scan['inputs'](kind)):
            total+=1
            for marked in (b,[193]+b):
                for q,iso in scan['isos'](path,marked):
                    placements+=1
                    if 42 in q:
                        continue
                    unextended+=1
                    i=classify(q)
                    if i is not None:
                        matches.append(dict(source=source,long=i,isometry=iso,vertices=q))
        archives.append(dict(edges=int(kind),archived_paths=total,marked_arm_placements=placements,
                             placements_without_42=unextended,family_matches=matches))
    out=dict(no42_witness=dict(file=case.name,long_index=392,edges=189,verified_pairs=17955),
             archives=archives)
    (HERE/'attainment.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(out)


if __name__=='__main__':
    main()
