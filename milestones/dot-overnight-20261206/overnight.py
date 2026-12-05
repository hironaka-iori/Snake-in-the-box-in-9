from __future__ import annotations
import json,itertools as it,subprocess as sp,time,hashlib,os,sys,gzip,shutil
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
ROOT=Path(__file__).resolve().parent
S=ROOT/'tools/kissat/build/kissat'
V=ROOT/'tools/drat-trim/drat-trim'
ADJ=[[i^(1<<b) for b in range(9)] for i in range(512)]
P=lambda x:x.bit_count()%2
def dump(p,v):
 t=p.with_suffix('.part');t.write_text(json.dumps(v,indent=2)+'\n');t.replace(p)
class CNF:
 def __init__(self,n=0): self.n=n;self.rows=[]
 def new(self):self.n+=1;return self.n
 def clause(self,*xs):self.rows.append(tuple(xs))
 def total(self,xs,lim):
  if len(xs)<2:return xs
  m=len(xs)//2
  a=self.total(xs[:m],lim);b=self.total(xs[m:],lim)
  c=[self.new() for _ in range(min(lim,len(a)+len(b)))]
  for i in range(len(a)+1):
   for j in range(len(b)+1):
    if 0<i+j<=len(c):self.clause(*([-a[i-1]] if i else []),*([-b[j-1]] if j else []),c[i+j-1])
    if i+j<len(c):self.clause(*([a[i]] if i<len(a) else []),*([b[j]] if j<len(b) else []),-c[i+j])
  for l,r in zip(c,c[1:]):self.clause(-r,l)
  return c
 def exactly(self,xs,k):
  if not 0<=k<=len(xs):self.clause();return
  if not xs:return
  if k==0 or k==len(xs):
   for x in xs:self.clause(x if k else -x)
  else:
   a=self.total(xs,k+1)
   self.clause(a[k-1]);self.clause(-a[k])
 def degree(self,xs,lo,hi,guard=()):
  if lo>len(xs) or hi<0:self.clause(*guard);return
  for s in it.combinations(xs,hi+1):self.clause(*guard,*(-x for x in s))
  if lo>0:
   for s in it.combinations(xs,len(xs)-lo+1):self.clause(*guard,*s)
 def write(self,p):
  with p.open('w') as f:
   f.write(f'p cnf {self.n} {len(self.rows)}\n')
   for c in self.rows:f.write(' '.join(map(str,c))+' 0\n')

def components(sites):
 left=set(sites)
 while left:
  a=[left.pop()]
  for u in a:
   for v in ADJ[u]:
    if v in left:left.remove(v);a.append(v)
  yield a

def encode(row):
 run,ret,ports,tips=(row[k] for k in ('run','ret','ports','nativeTips'))
 native=set(run+ret); target=row.get('target',192); parity=row['p']; odd=target%2
 f=CNF();ids={v:f.new() for v in range(256,512) if v-256 not in native or v-256 in ports}
 es={v:f.new() for v in ids if (odd or P(v)==parity) and len(tips)<2}
 for v in ports:f.clause(ids[v+256])
 for k in [0,1]:
  f.exactly([x for v,x in ids.items() if P(v)==k],(target+1)//2+(not odd and k==parity)-sum(P(v)==k for v in native))
 if odd:
  for k in (0,1):f.exactly([e for v,e in es.items() if P(v)==k],1-sum(P(v)==k for v in tips))
 else:f.exactly(list(es.values()),2-len(tips))
 if 'forcedOppEnd' in row:
  ep=es.get(row['forcedOppEnd']+256);f.clause(*([ep] if ep else []))
 for v,x in ids.items():
  near=[ids[u] for u in ADJ[v] if u in ids]
  num=2-(v-256 in ports)
  if v in es:
   e=es[v];f.clause(-e,x)
   f.degree(near,num,num,(-x,e));f.degree(near,num-1,num-1,(-e,))
  else:f.degree(near,num,num,(-x,))
 # Any induced subgraph on a cube face is a linear forest.
 for dim,capacity in [(3,5),(4,8)]:
  for axes in it.combinations(range(9),dim):
   mask=sum(1<<i for i in axes)
   offsets=[sum(1<<axes[i] for i in range(dim) if j>>i&1) for j in range(1<<dim)]
   for a in range(512):
    if a&mask:continue
    face=[a^b for b in offsets]
    avail=[ids[v] for v in face if v in ids]
    top=capacity-sum(v in native for v in face)
    if top<0:f.clause()
    elif len(avail)>top:
     if len(avail)>9 and top>0:
      lim=f.total(avail,top+1);f.clause(-lim[top])
     else:f.degree(avail,0,top)
 # Fix small intrinsic cycles; longer detached cycles are handled after a SAT answer.
 for v in ids:
  for a,b in it.combinations([i for i in range(8) if not v>>i&1],2):
   cyc=(v,v^(1<<a),v^(1<<b),v^(1<<a)^(1<<b))
   if all(u in ids for u in cyc):f.clause(*(-ids[u] for u in cyc))
 return f,ids,native

def solve(row,sec,outdir):
 target=row.get('target',192); label=row['label']; w=outdir/label;w.mkdir(parents=True,exist_ok=True)
 dest=w/'result.json'
 if dest.exists():
  last=json.loads(dest.read_text())
  if last['status'] in ('certificate_checked','witness'):return last
 f,ids,native=encode(row);start=time.monotonic()
 cnf=w/'case.cnf';proof=w/'proof.drat';pout=w/'kissat.log';cuts=[]
 if (w/'cuts.json').exists():
  cuts=json.loads((w/'cuts.json').read_text())
  for cyc in cuts:f.clause(*(-ids[v] for v in cyc if v in ids))
 def finish(status,**more):
  result={'label':label,'target':target,'status':status,'seconds':round(time.monotonic()-start,2),'cycle_cuts':len(cuts),**more}
  dump(dest,result)
  return result
 while (left:=sec-(time.monotonic()-start))>0.5:
  f.write(cnf)
  proof.unlink(missing_ok=True)
  try:
   with pout.open('w') as log:
    p=sp.run([str(S),'-q',str(cnf),str(proof)],stdout=log,stderr=sp.STDOUT,timeout=left)
  except sp.TimeoutExpired:
   proof.unlink(missing_ok=True);return finish('timeout')
  if p.returncode==20:
   try:
    with (w/'drat-trim.log').open('w') as log:
     ck=sp.run([str(V),str(cnf),str(proof)],stdout=log,stderr=sp.STDOUT,timeout=max(1,min(150,sec-(time.monotonic()-start))))
    checked=ck.returncode==0 and 's VERIFIED' in (w/'drat-trim.log').read_text()
   except sp.TimeoutExpired:checked=False
   hashes={}
   if checked:
    for pth in (cnf,proof):
     hashes[pth.name]=hashlib.file_digest(pth.open('rb'),'sha256').hexdigest()
     with pth.open('rb') as f0,gzip.open(pth.with_suffix(pth.suffix+'.gz'),'wb',compresslevel=3) as f1:shutil.copyfileobj(f0,f1)
   proof.unlink(missing_ok=True)
   if checked:cnf.unlink(missing_ok=True)
   return finish('certificate_checked' if checked else 'unsat_not_replayed',sha256=hashes,clauses=len(f.rows))
  if p.returncode!=10:return finish('solver_error',returncode=p.returncode)
  proof.unlink(missing_ok=True)
  pos={int(x) for line in pout.read_text().splitlines() if line.startswith('v ') for x in line[2:].split() if int(x)>0}
  sites=native|{v for v,x in ids.items() if x in pos}
  assert len(sites)==target+1
  cs=list(components(sites))
  if len(cs)==1:
   ep=[v for v in sites if sum(u in sites for u in ADJ[v])==1]
   assert len(ep)==2
   path=[ep[0]];old=set(path)
   while (nxt:=[u for u in ADJ[path[-1]] if u in sites-old]):
    assert len(nxt)==1;path+=nxt;old.update(nxt)
   assert len(path)==target+1
   assert all(((u^v).bit_count()==1)==(j==i+1) for i,u in enumerate(path) for j,v in enumerate(path[i+1:],i+1))
   assert {v-256 for v in sites if v>=256 and v-256 in native}==set(row['ports'])
   return finish('witness',path=path)
  for c in cs:
   if all(sum(u in sites for u in ADJ[v])==2 for v in c):
    cuts.append(c);f.clause(*(-ids[v] for v in c if v in ids))
  dump(w/'cuts.json',cuts)
 return finish('timeout')

def main():
 rows=json.loads(Path(sys.argv[1]).read_text())
 end=float(sys.argv[2]);secs=float(sys.argv[3]);outdir=Path(sys.argv[4]);outdir.mkdir(parents=True,exist_ok=True)
 workers=int(sys.argv[5]) if len(sys.argv)>5 else 4
 def queue_rank(row):
  prev=outdir/row['label']/'result.json'
  if not prev.is_file():return 0
  try:status=json.loads(prev.read_text())['status']
  except (OSError,ValueError,KeyError):return 0
  return 2 if status in ('certificate_checked','witness') else 1
 rows.sort(key=queue_rank)
 def work(r):
  if time.time()+3>=end:return None
  try:return solve(r,min(secs,end-time.time()-2),outdir)
  except Exception as e:return {'label':r['label'],'status':'error','error':repr(e)}
 with ThreadPoolExecutor(max_workers=workers) as t:
  for ans in t.map(work,rows):
   if ans:print(json.dumps(ans),flush=True)
if __name__=='__main__': main()
