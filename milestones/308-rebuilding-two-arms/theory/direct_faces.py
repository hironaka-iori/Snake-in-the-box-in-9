"""Compare the dense five-cube counts against direct examination of its induced graph."""
import hashlib
import json
import subprocess
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from face_pairs import CSC, HERE


def orbit_masks(mask):
    orbit = {mask}
    queue = [mask]
    while queue:
        current = queue.pop()
        vertices = [i for i in range(32) if current >> i & 1]
        generators = [sum(1 << (i ^ 1) for i in vertices)]
        for j in range(4):
            flip = 3 << j
            generators.append(sum(1 << (i ^ flip if ((i >> j) ^ (i >> (j+1))) & 1 else i) for i in vertices))
        for other in generators:
            if other not in orbit:
                orbit.add(other)
                queue.append(other)
    return orbit


def main():
    with TemporaryDirectory() as raw:
        work=Path(raw)
        exe=work/'direct.exe'
        source=HERE/'DirectFaces.cs'
        subprocess.run([str(CSC),'/nologo','/optimize+','/out:'+str(exe),str(source)],check=True)
        subprocess.run([str(exe),str(work/'table'),str(work/'masks')],check=True)
        dense=[list(map(int,l.split())) for l in (work/'table').read_text().splitlines()]
        masks=set(map(int,(work/'masks').read_text().splitlines()))
    reference=json.loads((HERE/'face_pairs.json').read_bytes())
    if dense != [r[:4] for r in reference['rows'] if r[0]>=15]:
        raise ValueError('Census mismatch')
    sink=[]
    while masks:
        rep=min(masks)
        orbit=orbit_masks(rep)
        if not orbit<=masks: raise ValueError(rep)
        masks-=orbit
        vertices=[i for i in range(32) if rep>>i&1]
        steps=[sum(i < (i^(1<<j)) and rep>>(i^(1<<j))&1 for i in vertices) for j in range(5)]
        comps=16-sum(steps)
        sink.append(dict(mask=rep,vertices=vertices,orbit=len(orbit),components=comps,axis_edge_counts=steps))
    result=dict(compiler_source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),all_dense_rows_match=True,
                total_15=sum(a[3] for a in dense if a[0]==15),total_16=sum(x['orbit'] for x in sink),
                orbits_of_16=sink,counts=dense)
    (HERE/'direct_faces.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8',newline='\n')
    print(result['total_15'],result['total_16'],[(x['orbit'],x['components'],x['axis_edge_counts']) for x in sink])


if __name__=='__main__':
    main()
