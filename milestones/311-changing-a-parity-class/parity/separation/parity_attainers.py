"""Transport optimal parity-class maps back to the published chronological donor paths."""
from pathlib import Path
import json
HERE=Path(__file__).resolve().parent
data=json.loads(next(HERE.glob('overlap-0-80-v-80-86-p0-362880-u111-at67.json')).read_bytes())
classes=json.loads((HERE.parent/'classes.json').read_bytes())['classes']
paths=[r['vertex_sequence'] for r in json.loads((HERE.parents[3]/'work/bank9.json').read_bytes())]
def transform(x,a,h):return h^sum(((x>>k)&1)<<a[k] for k in range(9))
out=[]
for r in data['near_pairs']:
    for sa in classes[r['left']]['sources']:
        for sb in classes[r['right']]['sources']:
            a,b=sa['donor'],sb['donor'];qa=paths[a];qb=paths[b]
            pi=sa['permutation'];inv=[pi.index(k) for k in range(9)]
            def to_a(x):
                y=transform(x,sb['permutation'],sb['translation'])
                y=transform(y,r['permutation'],r['translation'])
                return transform(y^sa['translation'],inv,0)
            h=to_a(0);g=[(to_a(1<<k)^h).bit_length()-1 for k in range(9)]
            actual=[to_a(x) for x in qb];assert actual==[transform(x,g,h) for x in qb]
            common=set(qa)&set(actual);side=len(set(qa[sa['side']::2])&set(actual[sb['side']::2]))
            assert side==67
            out.append(dict(donors=[a,b],sides=[sa['side'],sb['side']],permutation=g,translation=h,
                        prescribed_parity=side,other_parity=len(common)-side,total=len(common)))
(HERE/'parity-attaining-donor-frames.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print([(r['donors'],r['total']) for r in out])
