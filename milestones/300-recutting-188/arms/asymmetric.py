"""Regrow the centre of an archived arm and freely reorient the opposite distal segment."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from arms import HERE,ROUND,arms,normal,old,vertices


NEAR=[sum(1<<(v^(1<<a)) for a in range(9)) for v in range(512)]


def extended(arm,k):
    path=vertices(arm);occupied=sum(1<<v for v in path)
    forms={};raw=0
    def grow(v,used,moves):
        nonlocal raw
        if len(moves)==k:
            raw+=1;table={}
            word=bytes(table.setdefault(a,len(table)) for a in (*reversed(moves),*arm))
            forms.setdefault(word,tuple(moves));return
        for a in range(9):
            w=v^(1<<a)
            if used>>w&1 or NEAR[w]&used!=1<<v:continue
            grow(w,used|1<<w,moves+[a])
    grow(0,occupied,[])
    return raw,forms


def tested(exe,work,width,batch,distal,distal_lines,long_source):
    inp=work/'arms.txt'
    with inp.open('w',encoding='ascii') as f:
        for w,_,_ in batch:print(','.join(map(str,vertices(w))),file=f)
        f.write(distal_lines)
    n=len(batch)
    lines=subprocess.check_output([exe,inp,'0',str(n),str(n),str(n+len(distal)),'all'],text=True).splitlines()
    row={};witness=None
    for line in lines:
        t=line.split()
        if t[0]=='PATH':
            i,j=map(int,t[1:3]);j-=n
            axes=list(map(int,t[3].split(',')));q=list(map(int,t[4].split(',')))
            long,index,moves=batch[i];right=distal[j]
            old.valid(q,9)
            assert len(q)==193 and sorted(set(axes))==sorted(axes)
            assert q==vertices(long)[::-1]+vertices([axes[a] for a in right])[1:]
            assert normal(q[:97][::-1])==long_source[index] and normal(q[96+width:])==right
            witness=dict(edges=192,path=q,original_arm=index,free_central_axes=moves,
                         distal_arm=j,axes=axes,long_word=list(long),distal_word=list(right))
        else:
            assert t[0] in ('DONE','STOP')
            row=dict(complete=t[0]=='DONE',pairs=int(t[1]),partial_permutations=int(t[2]))
    assert row and (witness is not None or row['complete'] and row['pairs']==n*len(distal))
    return row,witness


def run(args):
    k=args.freed
    directed=arms('records',0,96);sources=list(directed)
    short_sources=arms('records',0,96-k);short=list(short_sources)
    distal_lines=''.join(','.join(map(str,vertices(w)))+'\n' for w in short)
    start=args.start;stop=min(args.stop or len(sources),len(sources))
    assert 0<=start<stop and 1<=args.batch
    ext_counts=[];sums=Counter();batches=[];bank_hash=sha256();witness=None;pending=[]
    dest=HERE/f'asymmetric-{k}-{start}-{stop}.json'
    with TemporaryDirectory(prefix='snake300-asymmetric-') as tmp:
        work=Path(tmp);exe=work/'join.exe';code=HERE/'Join.cs'
        subprocess.run([old.CSC,'/nologo','/optimize+','/out:'+str(exe),code],check=True)
        def finish():
            row,hit=tested(exe,work,k,pending,short,distal_lines,sources)
            batches.append([len(pending),row['pairs'],row['partial_permutations']])
            sums['tested_pairs']+=row['pairs'];sums['partial_permutations']+=row['partial_permutations']
            pending.clear()
            if hit:
                hit['original_source']=directed[sources[hit['original_arm']]]
                hit['distal_source']=short_sources[short[hit['distal_arm']]]
                old.save(ROUND/'longer-snake.json',hit)
            return hit
        for i in range(start,stop):
            raw,forms=extended(sources[i],k)
            ext_counts.append([raw,len(forms)])
            sums['labelled_growths']+=raw;sums['rooted_extended_shapes']+=len(forms)
            for w,moves in forms.items():
                bank_hash.update(w);pending.append((w,i,moves))
                if len(pending)==args.batch:
                    witness=finish()
                    if witness:break
            if witness:break
        if pending and witness is None:witness=finish()
    report=dict(freed_central_edges=k,fixed_arm_edges=96,distal_edges=96-k,rooted_fixed_shapes=len(sources),
        rooted_distal_shapes=len(short),source_start=start,source_stop=stop,complete=witness is None,
        totals=sums,batches=batches,extension_counts=ext_counts,witness=witness,
        fixed_words_sha256=sha256(b''.join(sources)).hexdigest(),distal_words_sha256=sha256(b''.join(short)).hexdigest(),
        extended_words_sha256=bank_hash.hexdigest(),join_sha256=sha256(code.read_bytes()).hexdigest())
    old.save(dest,report)
    print('k',k,'source interval',start,stop,'distal shapes',len(short),'counts',dict(sums),'witness',bool(witness),flush=True)


if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('freed',type=int,choices=[1,2,3]);a.add_argument('--start',type=int,default=0)
    a.add_argument('--stop',type=int);a.add_argument('--batch',type=int,default=3000)
    run(a.parse_args())
