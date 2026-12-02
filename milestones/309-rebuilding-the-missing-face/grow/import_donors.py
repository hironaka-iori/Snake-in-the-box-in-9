from search309 import HERE,verify,masks
import argparse,json
from hashlib import sha256
from pathlib import Path
def main(a):
    f=Path(a.input).resolve();res=[];orb=masks()
    for r in json.loads(f.read_bytes())['examples']:
        if not r['whole_face']:continue
        cfg=r['source'];axes=sorted(range(9),key=lambda j:not cfg['axes']>>j&1)
        q=[sum(((v^cfg['fixed'])>>j&1)<<i for i,j in enumerate(axes)) for v in r['vertices']]
        verify(q,9,False);face=sum(1<<v for v in q if v<32);assert face in orb
        res.append(dict(edges=len(q)-1,vertices=q,face_mask=face,source=cfg))
    out=HERE/(f.stem+'-normalised.json')
    out.write_text(json.dumps(dict(source=str(f.relative_to(HERE.parent)),sha256=sha256(f.read_bytes()).hexdigest(),entries=res),separators=(',',':'))+'\n')
    print(len(res),max(r['edges'] for r in res))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('input');main(p.parse_args())
