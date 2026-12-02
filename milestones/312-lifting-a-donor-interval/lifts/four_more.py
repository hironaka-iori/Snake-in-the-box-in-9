"""Translate an interval by a vector of weight two, adding four port edges."""
from argparse import ArgumentParser
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import runpy,subprocess
from lift import HERE,M,CSC,inputs,checked,key,save
from four_cube import paths

def source(bank,a,b):
    if bank=="pool188":
        archive=M/"300-recutting-188"
        read=runpy.run_path(str(archive/"free/lift.py"))["source_rows"]
        out=[];j=0
        for row in read(archive/"level-1.json.gz"):
            q=row["path"]
            if len(q)!=189:continue
            if j>=a:out.append(q)
            j+=1
            if j>=b:break
        return 9,6558,out
    if bank=="q4":
        uniq={}
        for q in paths(3):uniq.setdefault(key(q),list(q))
        bank=list(uniq.values());return 4,len(bank),bank[a:b]
    if bank=="eight94":
        n,p=inputs("eight96");unique={}
        for q in p:
            for i in range(3):
                v=q[i:i+95];unique.setdefault(key(v),v)
        bank=list(unique.values());return n,len(bank),bank[a:b]
    n,records=inputs(bank);return n,len(records),records[a:b]

def comparison(parents,observed):
    singles=[set() for _ in range(8)]
    for p in paths(7):
        for d in range(16):
            q=tuple(v^d for v in p)
            for z,s in enumerate(singles):s.add(q[:z]+q[z+1:])
    expected=set();total=0
    for num,q in enumerate(parents):
        for a,b in combinations((1,2,4,8),2):
            mask=a^b
            for i in range(len(q)):
                for j in range(i,len(q)):
                    for l in (a,b):
                        for r in (a,b):
                            total+=1
                            p=tuple(q[:i+1]+[q[i]^l]+[v^mask for v in q[i:j+1]]+[q[j]^r]+q[j:])
                            if any(p[:z]+p[z+1:] in s for z,s in enumerate(singles)):
                                expected.add((num,mask,i,j,l,r))
    assert expected==observed,(expected-observed,observed-expected)
    return dict(comparisons=total,admissible=len(observed),excluded=total-len(observed))

def main(a):
    dim,bank_size,parents=source(a.bank,a.start,a.stop)
    stop=a.bank in ("pool188","pool189","near190","records")
    with TemporaryDirectory() as raw:
        w=Path(raw);exe=w/"increase.exe";src=w/"inputs";wins=w/"wins";stats=w/"stats"
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",HERE/"FourMore.cs"],check=True)
        src.write_text("\n".join(",".join(map(str,q)) for q in parents))
        subprocess.run(list(map(str,[exe,src,dim,int(stop),wins,stats,int(not stop)])),check=True)
        examples=[];observed=set()
        for line in wins.read_text().splitlines():
            num,mask,i,j,l,r,edit,vs=line.split();num,mask,i,j,l,r,edit=map(int,(num,mask,i,j,l,r,edit))
            q=list(map(int,vs.split(",")));p=parents[num]
            raw=p[:i+1]+[p[i]^l]+[v^mask for v in p[i:j+1]]+[p[j]^r]+p[j:]
            assert mask.bit_count()==2 and l.bit_count()==r.bit_count()==1 and l&mask and r&mask
            assert [z for z,(v,u) in enumerate(zip(q,raw)) if v!=u]==([] if edit<0 else [edit])
            checked(q,dim);assert len(q)==len(p)+4
            observed.add((num,mask,i,j,l,r))
            row=dict(source=num+a.start,translation=mask,interval=[i,j],port_bits=[l,r],edit=edit,
                     edges=len(q)-1,vertices=q)
            examples.append(row)
            if len(q)>192:save(HERE.parent/"longer-snake.json",row)
        labels=("source","scans","eligible_base","orders_checked","extra_defect_stars","pristine","repaired")
        rows=[dict(zip(labels,map(int,line.split()))) for line in stats.read_text().splitlines()]
        assert len(rows)==len(parents) or stop and examples
        for row,p in zip(rows,parents):
            row["source"]+=a.start
            row["intervals"]=comb(dim,2)*len(p)*(len(p)+1)//2
            row["port_orders"]=4*row["intervals"]
        totals={k:sum(r[k] for r in rows) for k in rows[0] if k!="source"}
        report=dict(bank=a.bank,source_edges=len(parents[0])-1,target_edges=len(parents[0])+3,
            donors=bank_size,range=[a.start,a.start+len(parents)],stop_on_record=stop,totals=totals,rows=rows,examples=examples)
        if a.bank=="q4":report["direct_comparison"]=comparison(parents,observed)
        save(HERE/f"plus4-{a.bank}-{a.start}-{a.start+len(parents)}.json",report)
        print(a.bank,a.start,len(rows),totals,len(examples),flush=True)

if __name__=="__main__":
    p=ArgumentParser();p.add_argument("bank");p.add_argument("start",type=int);p.add_argument("stop",type=int)
    main(p.parse_args())
