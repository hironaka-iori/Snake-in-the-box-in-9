"""Classify the occupied sets of the 176 one-chord terminal extensions."""
from collections import Counter,defaultdict
from parents import HERE,source_bank,word
import json

def main():
    rows=source_bank();indices={word(q):i for i,(_,q) in enumerate(rows)}
    edges=[];parts=defaultdict(set);spans=Counter()
    for i,(d,q) in enumerate(rows):
        hits=[k for k,x in enumerate(q[:-2]) if (x^q[-1]).bit_count()==1];assert len(hits)==1
        cut=hits[0];s=q[:cut+1]+q[cut+1:][::-1];j=indices[word(s)];assert j!=i
        donor=rows[j][0];assert donor!=d
        if i<j:
            edges.append(dict(walks=[i,j],donors=[d,donor],chord_span=len(q)-1-cut,initial_arm_edges=cut))
            spans[len(q)-1-cut]+=1;parts[donor].add(d);parts[d].add(donor)
    todo=set(range(131));groups=[]
    while todo:
        seed=todo.pop();c={seed};stack=[seed]
        while stack:
            for v in parts[stack.pop()]&todo:
                c.add(v);todo.remove(v);stack.append(v)
        groups.append(sorted(c))
    groups.sort(key=lambda s:(-len(s),s))
    res=dict(walks=len(rows),supports=len(edges),chord_spans=dict(sorted(spans.items())),supports_by_walk=edges,
             degree_by_donor=[len(parts[i]) for i in range(131)],degrees=dict(sorted(Counter(len(parts[i]) for i in range(131)).items())),components=groups,component_sizes=dict(sorted(Counter(map(len,groups)).items())))
    (HERE/'terminal-cycles.json').write_text(json.dumps(res,separators=(',',':'))+'\n')
    print(res['component_sizes'],len(set(tuple(sorted(e['donors'])) for e in edges)))
if __name__=='__main__':main()
