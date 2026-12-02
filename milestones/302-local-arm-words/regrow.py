"""Regrow every high path from the completed 14-edge census in the unrestricted cube."""
from collections import Counter,defaultdict
import json
from enumerate import HERE,bank,coordinates,normal,save,shape,verify,words


def vertices(word):
    q=[0]
    for a in word:q.append(q[-1]^(1<<int(a)))
    return q


def main():
    source=HERE/"q9-k14.json";data=json.loads(source.read_bytes())
    assert data["complete"]
    values=set()
    for file in (HERE/"q9-k14").glob("*.json"):
        values.update(json.loads(file.read_bytes())["high"])
    longer_words=words(bank(9)[0],15);departures=defaultdict(set)
    maxima=Counter();samples={};reached=defaultdict(set)
    for word in sorted(values):
        q=vertices(word); paths=[q];depth=len(word);top=depth
        for j in range(depth-14):
            local=normal(word[j:j+15])
            if local not in longer_words:departures[shape(local)].add(word)
        while paths and top<192:
            children={}
            for p in paths:
                occupied=set(p)
                for oriented in (p,p[::-1]):
                    end=oriented[-1]
                    for j in range(9):
                        v=end^(1<<j)
                        if v in occupied or any(v^(1<<i) in occupied and v^(1<<i)!=end for i in range(9)):continue
                        child=oriented+[v];key=shape(coordinates(child))
                        children[key]=child
                        reached[len(child)-1].add(key)
                        if len(child)==193:
                            verify(child,9);save(HERE/"longer-snake.json",dict(path=child,word=key,source=word))
            if not children:break
            top+=1;paths=list(children.values())
        maxima[(depth,top)]+=1;samples.setdefault((depth,top),word)
    upper=191 if data["oriented_counts"][192]==0 else 192
    assert upper==191 and data["unoriented_high_counts"]["191"]==data["reference_matches"]["191"]
    table={k:dict(number_paths=len(v),longest=max(map(len,v)),example=max(v,key=lambda x:(len(x),x))) for k,v in departures.items()}
    assert all(r["longest"]<upper for r in table.values())
    forms={r["word"] for r in json.loads((HERE.parent/"300-recutting-188/arms/departures-15.json").read_bytes())["patterns"]}
    assert set(table)<=forms
    save(HERE/"regrowth.json",dict(source=source.name,parents=len(values),maxima={str(k):v for k,v in maxima.items()},
         examples={str(k):v for k,v in samples.items()},reached_shapes={k:len(v) for k,v in reached.items()},
         departures_at_190=table,absent_from_high=sorted(forms-set(table))))
    print("regrowth",dict(maxima),"departures found",len(table),flush=True)


if __name__=="__main__":main()
