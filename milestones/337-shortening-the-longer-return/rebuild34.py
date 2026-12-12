"""Rebuild the opposite facet for a 34-edge long return and the full short return."""
from argparse import ArgumentParser
from collections import defaultdict
from datetime import datetime,timezone
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

HERE=Path(__file__).resolve().parent
M=HERE.parent
INDEX=M/'336-removing-the-native-extension/next/paths-34.json.gz'
sys.path.insert(0,str(M/'332-escaping-the-native-exchange-component/target'))
import decision
from model import encode,dynamic_cut,N,PREV,read,save,rebuild



@lru_cache(maxsize=1)
def inputs():
    a,b=read(PREV/'census.json')['fixed']
    short,=read(PREV/'maximum-18.json.gz')
    long=read(INDEX)
    return [[42]+a,b,short],long


def catalogue(ids,extra):
    assert extra==[42]
    arms,long=inputs()
    rows=[]
    for i in ids:
        paths=arms+[long[i]]
        native=set().union(*paths)
        pairs=tuple(tuple(sorted((p[0],p[-1]))) for p in paths)
        assert len(native)==99
        for path in paths:
            for k,v in enumerate(path):
                assert native.intersection(N[v])==set(path[max(0,k-1):k]+path[k+1:k+2])
        rows.append(dict(id=i,native=native,pairs=pairs))
    return rows


def formula(row,cnf):
    rows=catalogue(row['ids'],row['extensions'])
    f,x,selectors,_=encode(rows,row['minimum'])
    for ring in row['cycle_cuts']:
        dynamic_cut(f,x,rows,selectors,ring)
    assert f.save(cnf)==row['cnf_sha256']


def groups(ids,width):
    _,long=inputs()
    tips=defaultdict(list)
    for i in ids:
        tips[long[i][0],long[i][-1]].append(i)
    for g in sorted(tips.values(),key=len,reverse=True):
        rest=set(g)
        while rest:
            i=min(rest)
            batch=[i]
            rest.remove(i)
            common=set(long[i])
            while rest and len(batch)<width:
                j=min(rest,key=lambda t:(len(common-set(long[t])),t))
                batch.append(j)
                rest.remove(j)
                common.intersection_update(long[j])
            yield batch


def main():
    parser=ArgumentParser()
    parser.add_argument('--until',required=True)
    parser.add_argument('--tip',type=int,default=82)
    parser.add_argument('--ids',type=int,nargs='+')
    parser.add_argument('--width',type=int,default=14)
    parser.add_argument('--level',type=int,default=192)
    parser.add_argument('--seconds',type=int,default=50)
    parser.add_argument('--seed',type=int,default=337)
    args=parser.parse_args()
    file=HERE/'results.json'
    records=read(file) if file.exists() else []
    if any(r.get('edges',0)>=192 for r in records):
        return
    complete={i for r in records if r['status']=='excluded' and r['minimum']<=args.level for i in r['ids']}
    complete.update(r['long_index'] for r in records if r.get('edges',0)>=args.level)
    _,long=inputs()
    ids=args.ids or [i for i,p in enumerate(long) if args.tip in (p[0],p[-1])]
    decision.HERE=HERE
    decision.catalogue=catalogue
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        checker=rebuild.masks.compilers(work)
        for batch in groups(sorted(set(ids)-complete),args.width):
            if datetime.now(timezone.utc).strftime('%H:%M:%S')>=args.until:
                return
            print(batch,args.level,flush=True)
            row=decision.solve(batch,[42],args.level,args.seconds,args.seed,work,checker)
            records.append(row)
            save(file,records)
            print(row['status'],row.get('edges'),row.get('compressed_bytes'),flush=True)
            if row.get('edges',0)>=192:
                return


if __name__=='__main__':
    main()
