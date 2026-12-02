"""Recover the literal representative of every capped chart in the grid scan."""
import json
from pathlib import Path
from arms import HERE,four

def visible_key(q,mask):
    steps=[(a^b) & ~mask for a,b in zip(q,q[1:])]
    def directed(word):
        rename={0:0}
        return bytes(rename.setdefault(v,len(rename)) for v in word)
    return min(directed(steps),directed(reversed(steps)))

def low_four(v,mask):
    axes=[a for a in range(9) if mask>>a&1]+[a for a in range(9) if not (mask>>a&1)]
    return sum(((v>>a)&1)<<i for i,a in enumerate(axes))

def main():
    donors,*_=four.banks('records');known={};seen=set();count=0
    for f in sorted(HERE.glob('records-145-*-step6-cap200000.json')):
        data=json.loads(f.read_bytes());seen.update(range(*data['range']))
        for i,mask,j in data['capped_charts']:
            count+=1
            q=donors[i][j:j+146];key=visible_key(q,mask)
            row=known.setdefault(key,dict(label=f'{i}:{mask}:{j}',vertices=[low_four(v,mask) for v in q],charts=[]))
            row['charts'].append([i,mask,j])
    assert seen==set(range(131))
    result=dict(original_chart_count=count,entries=list(known.values()))
    (HERE/'capped-grid.json').write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='ascii')
    print(count,len(known))
if __name__=='__main__':main()
