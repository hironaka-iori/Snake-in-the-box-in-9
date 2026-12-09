/* symdef: soft-symmetry snakepit annealing (sym2 plus asymmetric "defect" vertices).
 * With -mu MU > 0 the state is an arbitrary induced linear forest S of Q9; moves remove a random
 * subcube together with its sigma-image and refill with whole sigma-orbits first, then at most two
 * single (asymmetric) vertices that touch a fragment.  Energy E = beta*|c-1| - |S| + MU*|D|,
 * D = {x in S : sigma(x) not in S}.  Target: one path that is sigma-symmetric except for a few
 * defects (the archived 191s are of this form with |D| = 2: one connector, one end vertex).
 * At most WCAP (-wcap, default 30) distinct snakes with exactly REPORT edges are written per run;
 * longer ones always.  Every single-path state with >= REPORT-2 edges is extended exhaustively, checked and written.
 * The text below is the sym2 header (all sym2 modes still work when -mu is not given).
 *
 * sym2: G-invariant snakepit annealing for involutions WITHOUT a centre (translation type).
 * Derived from sym.c (which requires a centre, i.e. snakes reversed by sigma).  Here sigma is a
 * fixed-point-free involution with min |x ^ sigma(x)| >= 2, so an invariant induced linear forest
 * has an even number of components; the target is c = CT = 2: a path P and its disjoint,
 * non-adjacent image sigma(P).  Bank analysis: 18 archived 191s are exactly such a pair with
 * 95 + 95 vertices, one asymmetric connector vertex and one asymmetric end vertex.
 * Energy E = beta*|c-CT| - v.  Whenever c == CT and v >= VMIN the two paths are joined
 * asymmetrically (trim <= 2 at the joined ends, 1- or 2-vertex connector, exhaustive end
 * extension); joined snakes with >= REPORT edges are checked pairwise and written to OUT.
 * usage: sym2 -n 9 -s SEED -t secs -perm p0,..,p8 -x mask [-b beta] [-T temp] [-dmin 2 -dmax 4]
 *             [-c CT] [-vmin VMIN] [-r REPORT] [-o out] [-T1 Tend -per PROPS] [-nocyc] [-cmin CMIN]
 * -cb CB: energy bonus for being in the closed (coil) state.
 * -T1: sawtooth temperature from T to T1 over PROPS proposals, repeated.
 * Invariant cycles (coils on which sigma acts as a half-turn) are allowed as a second target:
 * penalty beta*max(0,c-CT) with c counting the single invariant cycle as one component.  Each new
 * coil with >= CMIN vertices is written to OUT.coils and cut at every vertex, the cut snake is
 * extended exhaustively at both ends.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
static int N=9, V; static int perm[16]; static int tx=0;
static unsigned long long rs[4];
static unsigned long long rotl(unsigned long long x,int k){return (x<<k)|(x>>(64-k));}
static unsigned long long rnd(void){unsigned long long r=rotl(rs[1]*5,7)*9,t=rs[1]<<17;rs[2]^=rs[0];rs[3]^=rs[1];rs[1]^=rs[2];rs[0]^=rs[3];rs[2]^=t;rs[3]=rotl(rs[3],45);return r;}
static double urand(void){return (rnd()>>11)*(1.0/9007199254740992.0);}
static int sig[1024]; static unsigned char occ[1024]; static int deg[1024];
static int nv=0, ne=0, nd=0; static double MU=0;
static int applys(int x){int y=0;for(int i=0;i<N;i++) if(x>>i&1) y|=1<<perm[i]; return y^tx;}
static double now(void){struct timespec ts;clock_gettime(CLOCK_MONOTONIC,&ts);return ts.tv_sec+1e-9*ts.tv_nsec;}
static void addv(int u){ if(occ[sig[u]]&&sig[u]!=u) nd--; else if(sig[u]!=u) nd++; occ[u]=1;nv++;ne+=deg[u];for(int i=0;i<N;i++)deg[u^(1<<i)]++;}
static void remv(int u){ if(occ[sig[u]]&&sig[u]!=u) nd++; else if(sig[u]!=u) nd--; occ[u]=0;nv--;ne-=deg[u];for(int i=0;i<N;i++)deg[u^(1<<i)]--;}
/* walk component of u; returns 1 if it is a cycle */
static int iscycle(int u){
  if(deg[u]!=2) return 0;
  int prev=-1,cur=u,steps=0;
  while(1){ int nx=-1; for(int i=0;i<N;i++){int w=cur^(1<<i); if(occ[w]&&w!=prev){nx=w;break;}}
    if(nx<0) return 0; if(deg[nx]<2) return 0; prev=cur;cur=nx; if(cur==u) return 1; if(++steps>V) return 0; }
}
static int cycflag=0, cycv=-1, ALLOWCYC=1, PIN=0, A0=-1, X0=-1; static unsigned char blk[1024];
/* 0: u not on a cycle; 1: on a cycle not containing b; 2: on a cycle containing b */
static int cycthrough(int u,int b){
  if(deg[u]!=2) return 0;
  int prev=-1,cur=u,steps=0,hit=0;
  while(1){ int nx=-1; for(int i=0;i<N;i++){int w=cur^(1<<i); if(occ[w]&&w!=prev){nx=w;break;}}
    if(nx<0) return 0; if(deg[nx]<2) return 0; prev=cur;cur=nx; if(cur==b) hit=1; if(cur==u) return 1+hit; if(++steps>V) return 0; }
}
/* try to add orbit of u; returns number added (0 if invalid) */
static int addorbit(int u,int*buf){
  int a=u,b=sig[u]; if(occ[a]||occ[b]||blk[a]||blk[b]) return 0;
  addv(a); if(b!=a) addv(b);
  int ok=1; int vs[2]={a,b}; int m=(b!=a)?2:1;
  for(int k=0;k<m&&ok;k++){int x=vs[k]; if(deg[x]>2) ok=0; for(int i=0;i<N&&ok;i++){int w=x^(1<<i); if(occ[w]&&deg[w]>2) ok=0;}}
  if(ok&&PIN==2&&A0>=0&&occ[A0]&&deg[A0]>1) ok=0;
  if(ok){ int cy=cycthrough(a,b); if(cy==1) ok=0; else if(cy==2){ if(ALLOWCYC&&!cycflag&&m==2){cycflag=1;cycv=a;} else ok=0; } else if(m==2&&iscycle(b)) ok=0; }
  if(!ok){ if(b!=a) remv(b); remv(a); return 0; }
  buf[0]=a; if(m==2) buf[1]=b; return m;
}
static int addsingle(int x){
  if(occ[x]||blk[x]) return 0;
  addv(x); int ok=1; if(deg[x]>2) ok=0; for(int i=0;i<N&&ok;i++){int w=x^(1<<i); if(occ[w]&&deg[w]>2) ok=0;}
  if(ok&&iscycle(x)) ok=0;
  if(!ok){ remv(x); return 0; } return 1;
}
static int bestout=0; static FILE*out; static double t0;
static void report_components(int minedges){
  /* print every path component with edges > bestout */
  static unsigned char seen[1024]; memset(seen,0,V);
  for(int u=0;u<V;u++) if(occ[u]&&!seen[u]&&deg[u]<=1){
    static int path[1024]; int L=0,prev=-1,cur=u;
    while(cur>=0){ path[L++]=cur; seen[cur]=1; int nx=-1; for(int i=0;i<N;i++){int w=cur^(1<<i); if(occ[w]&&w!=prev){nx=w;break;}} prev=cur; cur=nx; }
    if(L-1>bestout && L-1>=minedges){ bestout=L-1;
      fprintf(out,"BEST v=%d edges=%d t=%.0f :",L,L-1,now()-t0); for(int k=0;k<L;k++) fprintf(out," %d",path[k]); fprintf(out,"\n"); fflush(out);}
    else if(L-1>bestout) bestout=L-1;
  }
}
static int CT=2, VMIN=186, REP=191, bestjoin=0; static double tjoin=0; static unsigned long long SEED;
static int pos9[1024], extbest, extseq[64], extcur[64];
static void extdfs(int u,int d,int maxd){
  if(d>extbest){extbest=d;memcpy(extseq,extcur,sizeof(int)*d);} if(d>=maxd) return;
  for(int b=0;b<N;b++){int w=u^(1<<b); if(pos9[w]>=0) continue; int ok=1;
    for(int c=0;c<N&&ok;c++){int y=w^(1<<c); if(y!=u&&pos9[y]>=0) ok=0;}
    if(!ok) continue; pos9[w]=5000+d; extcur[d]=w; extdfs(w,d+1,maxd); pos9[w]=-1; }
}
static int extend(int*s,int n){
  for(int rep=0;rep<2;rep++){ for(int i=0;i<V;i++)pos9[i]=-1; for(int i=0;i<n;i++)pos9[s[i]]=i;
    extbest=0; extdfs(s[n-1],0,12); for(int i=0;i<extbest;i++) s[n++]=extseq[i];
    for(int i=0,j=n-1;i<j;i++,j--){int t=s[i];s[i]=s[j];s[j]=t;} }
  return n;
}
static int checkfull(int*s,int n){
  static int idx[1024]; for(int i=0;i<V;i++)idx[i]=-1;
  for(int i=0;i<n;i++){ if(idx[s[i]]>=0) return 0; idx[s[i]]=i; }
  for(int i=0;i<n;i++) for(int b=0;b<N;b++){int j=idx[s[i]^(1<<b)]; if(j>=0&&j!=i-1&&j!=i+1) return 0;}
  for(int i=0;i+1<n;i++) if(__builtin_popcount(s[i]^s[i+1])!=1) return 0;
  return 1;
}
/* join the two path components; returns best edge count, writes if >= REP */
static void tryjoin(void){
  static int comp[2][1024]; int len[2]={0,0}, nc=0; static unsigned char seen[1024]; memset(seen,0,V);
  for(int u=0;u<V&&nc<2;u++) if(occ[u]&&!seen[u]&&deg[u]<=1){ int L=0,prev=-1,cur=u;
    while(cur>=0){ comp[nc][L++]=cur; seen[cur]=1; int nx=-1; for(int i=0;i<N;i++){int w=cur^(1<<i); if(occ[w]&&w!=prev){nx=w;break;}} prev=cur; cur=nx; }
    len[nc++]=L; }
  if(nc<2) return;
  static int sq[2048], A[1024], B[1024];
  for(int fa=0;fa<2;fa++) for(int fb=0;fb<2;fb++) for(int ta=0;ta<=2;ta++) for(int tb=0;tb<=2;tb++){
    int la=len[0]-ta, lb=len[1]-tb; if(la<1||lb<1) continue;
    int ea=fa?comp[0][ta]:comp[0][len[0]-1-ta], eb=fb?comp[1][len[1]-1-tb]:comp[1][tb];
    int dd=__builtin_popcount(ea^eb); if(dd<2||dd>3) continue;
    for(int i=0;i<len[0];i++) A[i]=fa?comp[0][len[0]-1-i]:comp[0][i];
    for(int i=0;i<len[1];i++) B[i]=fb?comp[1][len[1]-1-i]:comp[1][i];
    int diff=ea^eb, bits[3], nbit=0; for(int b=0;b<N;b++) if(diff>>b&1) bits[nbit++]=b;
    int np_= dd==2?2:6;
    for(int z=0;z<np_;z++){
      int n=0; for(int i=0;i<la;i++) sq[n++]=A[i];
      if(dd==2){ sq[n++]=ea^(1<<bits[z]); }
      else { static const int o[6][2]={{0,1},{0,2},{1,0},{1,2},{2,0},{2,1}}; int x=ea^(1<<bits[o[z][0]]); sq[n++]=x; sq[n++]=x^(1<<bits[o[z][1]]); }
      for(int i=tb;i<len[1];i++) sq[n++]=B[i];
      if(n-1+24<REP) continue;
      if(!checkfull(sq,n)) continue;
      n=extend(sq,n);
      if(n-1>bestjoin){ bestjoin=n-1; tjoin=now()-t0; fprintf(stderr,"t %.1f join %d (v=%d)\n",tjoin,bestjoin,nv); }
      if(n-1>=REP && checkfull(sq,n)){ fprintf(out,"BEST edges=%d v=%d seed=%llu perm=",n-1,nv,SEED); for(int i=0;i<N;i++) fprintf(out,"%d%s",perm[i],i<N-1?",":""); fprintf(out," x=%d :",tx);
        for(int i=0;i<n;i++) fprintf(out," %d",sq[i]); fprintf(out,"\n"); fflush(out); }
    }
  }
}
#define PEN(c) ((MU>0?fabs((c)-1.0):((c)>CT?(c)-CT:0))+MU*nd/beta_g)
static double beta_g=4;
#define HN 65536
static unsigned long long hset[HN], zob[1024]; static long ncoil=0; static int bestcoil=0, bestcut=0, CMIN=190; static FILE*coilf;
static void trycoil(void){
  static int cy[1024], sq[2048]; int L=0,prev=-1,cur=cycv; unsigned long long h=0;
  do{ cy[L++]=cur; h^=zob[cur]; int nx=-1; for(int i=0;i<N;i++){int w=cur^(1<<i); if(occ[w]&&w!=prev){nx=w;break;}} prev=cur; cur=nx; }while(cur!=cycv&&cur>=0&&L<V);
  if(cur!=cycv||L!=nv) return;
  unsigned k=(unsigned)(h%HN); for(int pr=0;pr<64;pr++){ if(hset[k]==h) return; if(!hset[k]) break; k=(k+1)%HN; }
  hset[k]=h; ncoil++;
  if(L>bestcoil){bestcoil=L; fprintf(stderr,"t %.1f coil %d\n",now()-t0,L);}
  if(coilf){ fprintf(coilf,"COIL len=%d seed=%llu x=%d perm=",L,SEED,tx); for(int i=0;i<N;i++) fprintf(coilf,"%d%s",perm[i],i<N-1?",":""); fprintf(coilf," :"); for(int i=0;i<L;i++) fprintf(coilf," %d",cy[i]); fprintf(coilf,"\n"); fflush(coilf); }
  for(int i=0;i<L;i++) for(int dir=0;dir<2;dir++){
    int n=0; if(!dir) for(int j=1;j<L;j++) sq[n++]=cy[(i+j)%L]; else for(int j=L-1;j>=1;j--) sq[n++]=cy[(i+j)%L];
    n=extend(sq,n);
    if(n-1>bestcut){bestcut=n-1; fprintf(stderr,"t %.1f coilcut %d (coil %d)\n",now()-t0,bestcut,L);}
    if(n-1>=REP && checkfull(sq,n)){ fprintf(out,"BEST edges=%d coil=%d seed=%llu perm=",n-1,L,SEED); for(int q=0;q<N;q++) fprintf(out,"%d%s",perm[q],q<N-1?",":""); fprintf(out," x=%d :",tx);
      for(int q=0;q<n;q++) fprintf(out," %d",sq[q]); fprintf(out,"\n"); fflush(out); }
  }
}
/* general asymmetric completion of a two-path state: trim up to TRIM vertices at the joined ends,
 * connect them by an induced path of free vertices (exhaustive DFS, <= MAXC vertices), extend ends */
static int TRIM=3, MAXC=8, WCAP=30; static long njw=0; static unsigned long long hset2[HN]; static long njoin=0;
static int jA[1024], jB[1024], jla, jlb, jtb, jeb, jcon[32], jlenB;
static void jfinish(int m){
  static int sq[2048]; int n=0; for(int i=0;i<jla;i++) sq[n++]=jA[i]; for(int i=0;i<m;i++) sq[n++]=jcon[i]; for(int i=jtb;i<jlenB;i++) sq[n++]=jB[i];
  if(n+3<REP) return;
  if(!checkfull(sq,n)) return;
  int n0=n; n=extend(sq,n);
  for(int i=0;i<V;i++) pos9[i]=-1; for(int i=0;i<jla;i++) pos9[jA[i]]=i; for(int i=jtb;i<jlenB;i++) pos9[jB[i]]=2000+i; for(int i=0;i+1<m;i++) pos9[jcon[i]]=9000+i;
  if(n-1>bestjoin){ bestjoin=n-1; tjoin=now()-t0; fprintf(stderr,"t %.1f join %d (before ext %d, conn %d, v=%d)\n",tjoin,bestjoin,n0-1,m,nv); }
  if(n-1==REP && ++njw>WCAP) return;
  if(n-1>=REP && checkfull(sq,n)){ if(n-1>REP) fprintf(stderr,"FOUND %d edges (join)\n",n-1); fprintf(out,"BEST edges=%d v=%d conn=%d seed=%llu perm=",n-1,nv,m,SEED); for(int i=0;i<N;i++) fprintf(out,"%d%s",perm[i],i<N-1?",":""); fprintf(out," x=%d :",tx);
    for(int i=0;i<n;i++) fprintf(out," %d",sq[i]); fprintf(out,"\n"); fflush(out); }
}
static void jdfs(int u,int d,int maxd){
  for(int b=0;b<N;b++){ int w=u^(1<<b); if(pos9[w]>=0) continue;
    int other=0, toeb=0; for(int c=0;c<N;c++){int y=w^(1<<c); if(y==u||pos9[y]<0) continue; if(y==jeb) toeb=1; else {other=1;break;}}
    if(other) continue;
    jcon[d]=w;
    if(toeb){ jfinish(d+1); continue; }
    if(d+1<maxd && __builtin_popcount(w^jeb)-1<=maxd-d-1){ pos9[w]=9000+d; jdfs(w,d+1,maxd); pos9[w]=-1; }
  }
}
static void tryjoin2(void){
  static int comp[2][1024]; int len[2]={0,0}, nc=0; static unsigned char seen[1024]; memset(seen,0,V);
  unsigned long long h=0; for(int u=0;u<V;u++) if(occ[u]) h^=zob[u];
  unsigned k=(unsigned)(h%HN); for(int pr=0;pr<64;pr++){ if(hset2[k]==h) return; if(!hset2[k]) break; k=(k+1)%HN; }
  hset2[k]=h; njoin++;
  for(int u=0;u<V&&nc<2;u++) if(occ[u]&&!seen[u]&&deg[u]<=1){ int L=0,prev=-1,cur=u;
    while(cur>=0){ comp[nc][L++]=cur; seen[cur]=1; int nx=-1; for(int i=0;i<N;i++){int w=cur^(1<<i); if(occ[w]&&w!=prev){nx=w;break;}} prev=cur; cur=nx; }
    len[nc++]=L; }
  if(nc<2) return;
  for(int fa=0;fa<2;fa++) for(int fb=0;fb<2;fb++) for(int ta=0;ta<=TRIM;ta++) for(int tb=0;tb<=TRIM;tb++){
    jla=len[0]-ta; int lb=len[1]-tb; if(jla<1||lb<1) continue;
    int need=REP+1-2-(jla+lb); if(need<1) need=1;   /* connector vertices needed assuming <= 2 from extension */
    if(need>MAXC) continue;
    int ea=fa?comp[0][ta]:comp[0][len[0]-1-ta]; jeb=fb?comp[1][len[1]-1-tb]:comp[1][tb];
    int dd=__builtin_popcount(ea^jeb); if(dd<2||dd-1>MAXC) continue;
    for(int i=0;i<len[0];i++) jA[i]=fa?comp[0][len[0]-1-i]:comp[0][i];
    for(int i=0;i<len[1];i++) jB[i]=fb?comp[1][len[1]-1-i]:comp[1][i];
    jtb=tb; jlenB=len[1];
    for(int i=0;i<V;i++) pos9[i]=-1; for(int i=0;i<jla;i++) pos9[jA[i]]=i; for(int i=tb;i<len[1];i++) pos9[jB[i]]=2000+i;
    jdfs(ea,0,MAXC);
  }
}
static int best1=0; static long nrep1=0;
static void report1(void){ /* CT=1: the single invariant path is itself a snake */
  static int sq[2048]; int st=-1; for(int u=0;u<V;u++) if(occ[u]&&deg[u]<=1){st=u;break;} if(st<0) return;
  int n=0,prev=-1,cur=st; while(cur>=0&&n<V){ sq[n++]=cur; int nx=-1; for(int i=0;i<N;i++){int w=cur^(1<<i); if(occ[w]&&w!=prev){nx=w;break;}} prev=cur; cur=nx; }
  if(n!=nv||!checkfull(sq,n)) return; int n0=n; n=extend(sq,n);
  if(n-1>best1){ best1=n-1; fprintf(stderr,"t %.1f single %d (sym %d)\n",now()-t0,best1,n0-1); }
  if(n-1>=REP){ unsigned long long h=0; for(int i=0;i<n;i++) h^=zob[sq[i]]; unsigned k=(unsigned)(h%HN); int dup=0; for(int pr=0;pr<64;pr++){ if(hset2[k]==h){dup=1;break;} if(!hset2[k]) break; k=(k+1)%HN; } if(dup) return; hset2[k]=h; nrep1++; if(n-1==REP && nrep1>WCAP) return; }
  if(n-1>=REP && checkfull(sq,n)){ if(n-1>REP) fprintf(stderr,"FOUND %d edges\n",n-1); fprintf(out,"BEST edges=%d sym=%d single seed=%llu perm=",n-1,n0-1,SEED); for(int i=0;i<N;i++) fprintf(out,"%d%s",perm[i],i<N-1?",":""); fprintf(out," x=%d :",tx);
    for(int i=0;i<n;i++) fprintf(out," %d",sq[i]); fprintf(out,"\n"); fflush(out); }
}
static int bestpin=0; static double tpin=0;
static void pinjoin(void){
  static int pa[1024], sq[2048]; int L=0,prev=-1,cur=A0;
  if(!occ[A0]||(PIN==2&&deg[A0]>1)) return;
  if(PIN==1&&sig[A0]!=A0) prev=sig[A0];
  while(cur>=0){ pa[L++]=cur; int nx=-1; for(int i=0;i<N;i++){int w=cur^(1<<i); if(occ[w]&&w!=prev){nx=w;break;}} prev=cur; cur=nx; if(L>V) return; }
  int n=0; for(int i=L-1;i>=0;i--) sq[n++]=pa[i];
  if(PIN==2) sq[n++]=X0;            /* asymmetric centre */
  for(int i=(PIN==1&&sig[A0]==A0)?1:0;i<L;i++) sq[n++]=sig[pa[i]];
  if(!checkfull(sq,n)) { static int warned=0; if(!warned++) fprintf(stderr,"pinjoin: invalid (n=%d)\n",n); return; }
  int n0=n; n=extend(sq,n);
  if(n-1>bestpin){ bestpin=n-1; tpin=now()-t0; fprintf(stderr,"t %.1f pin %d (sym %d, v=%d)\n",tpin,bestpin,n0-1,nv); }
  if(n-1>=REP && checkfull(sq,n)){ fprintf(out,"BEST edges=%d sym=%d pin=%d seed=%llu perm=",n-1,n0-1,PIN,SEED); for(int i=0;i<N;i++) fprintf(out,"%d%s",perm[i],i<N-1?",":""); fprintf(out," x=%d :",tx);
    for(int i=0;i<n;i++) fprintf(out," %d",sq[i]); fprintf(out,"\n"); fflush(out); }
}
static double CB=0; static double T1=-1, PER=5e6, lastfr=0; static int VERB=0;
int main(int argc,char**argv){
  unsigned long long seed=1; double tl=600,beta=4,T=0.65; int dmin=2,dmax=4,rmin=191; const char*on=NULL; const char*ps=NULL; int xset=0;
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"-n")) N=atoi(argv[++i]); else if(!strcmp(argv[i],"-s")) seed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-t")) tl=atof(argv[++i]); else if(!strcmp(argv[i],"-b")) beta=atof(argv[++i]);
    else if(!strcmp(argv[i],"-T")) T=atof(argv[++i]); else if(!strcmp(argv[i],"-dmin")) dmin=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-dmax")) dmax=atoi(argv[++i]); else if(!strcmp(argv[i],"-r")) rmin=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-o")) on=argv[++i]; else if(!strcmp(argv[i],"-perm")) ps=argv[++i];
    else if(!strcmp(argv[i],"-x")) {tx=atoi(argv[++i]); xset=1;}
    else if(!strcmp(argv[i],"-c")) CT=atoi(argv[++i]); else if(!strcmp(argv[i],"-nocyc")) ALLOWCYC=0; else if(!strcmp(argv[i],"-pin")) PIN=1; else if(!strcmp(argv[i],"-cb")) CB=atof(argv[++i]); else if(!strcmp(argv[i],"-wcap")) WCAP=atoi(argv[++i]); else if(!strcmp(argv[i],"-mu")) {MU=atof(argv[++i]); ALLOWCYC=0; CT=1;} else if(!strcmp(argv[i],"-v")) VERB=1; else if(!strcmp(argv[i],"-T1")) T1=atof(argv[++i]); else if(!strcmp(argv[i],"-per")) PER=atof(argv[++i]); else if(!strcmp(argv[i],"-cmin")) CMIN=atoi(argv[++i]); else if(!strcmp(argv[i],"-vmin")) VMIN=atoi(argv[++i]);
  }
  beta_g=beta; double Tstart=T; SEED=seed; REP=rmin; V=1<<N; rs[0]=seed*0x9E3779B97F4A7C15ULL+1; rs[1]=seed^0xD1B54A32D192ED03ULL; rs[2]=0x1234567; rs[3]=seed*7+3; for(int i=0;i<20;i++) rnd();
  out=on?fopen(on,"a"):stdout; if(on){ static char cn[1024]; snprintf(cn,sizeof cn,"%s.coils",on); coilf=fopen(cn,"a"); }
  for(int i=0;i<1024;i++) zob[i]=rnd()|1;
  for(int i=0;i<N;i++) perm[i]=i;
  if(ps){ int k=0; const char*p=ps; while(*p&&k<N){perm[k++]=atoi(p); while(*p&&*p!=',')p++; if(*p)p++;} if(!xset) tx=0; }
  else { /* random involution: k transpositions (0..4), t constant on pi-orbits, not identity */
    do{ for(int i=0;i<N;i++) perm[i]=i; int k=rnd()%5; int idx[16]; for(int i=0;i<N;i++) idx[i]=i;
      for(int i=N-1;i>0;i--){int j=rnd()%(i+1);int z=idx[i];idx[i]=idx[j];idx[j]=z;}
      for(int j=0;j<k;j++){perm[idx[2*j]]=idx[2*j+1]; perm[idx[2*j+1]]=idx[2*j];}
      tx=0; for(int i=0;i<N;i++) if(perm[i]>=i && (rnd()&1)) { tx|=1<<i; tx|=1<<perm[i]; }
      int id=(tx==0); for(int i=0;i<N;i++) if(perm[i]!=i) id=0;
      /* a sigma-reversed snake needs a centre: a fixed vertex or an x with sigma(x) adjacent to x */
      int centre=0; for(int x=0;x<(1<<N)&&!centre;x++) if(__builtin_popcount(applys(x)^x)<=1) centre=1;
      (void)centre; if(!id) break; }while(1);
  }
  for(int x=0;x<V;x++){ sig[x]=applys(x); }
  for(int x=0;x<V;x++) if(sig[sig[x]]!=x){fprintf(stderr,"not an involution\n");return 1;}
  int nfix=0; for(int x=0;x<V;x++) nfix+=(sig[x]==x);
  fprintf(stderr,"SIGMA perm="); for(int i=0;i<N;i++) fprintf(stderr,"%d%s",perm[i],i<N-1?",":""); fprintf(stderr," x=%d fixed=%d seed=%llu\n",tx,nfix,seed);
  memset(occ,0,sizeof occ); memset(deg,0,sizeof deg);
  if(PIN){ /* centre: fixed vertex (j=0), adjacent pair (j=1), or distance-2 pair with an asymmetric middle vertex (j=2) */
    int md=99; for(int x=0;x<V;x++){int d=__builtin_popcount(sig[x]^x); if(d<md) md=d;}
    if(md>2){ fprintf(stderr,"no centre (min dist %d)\n",md); return 1; }
    do A0=rnd()%V; while(__builtin_popcount(sig[A0]^A0)!=md);
    if(md==2){ PIN=2; int df=sig[A0]^A0; X0=A0^(df&-df); int xs[2]={X0,sig[X0]};
      for(int q=0;q<2;q++){ blk[xs[q]]=1; for(int i=0;i<N;i++){int w=xs[q]^(1<<i); if(w!=A0&&w!=sig[A0]) blk[w]=1;} } 
      for(int x=0;x<V;x++) if(blk[x]) blk[sig[x]]=1; }
    else PIN=1;
    CT = md==0 ? 1 : 2; if(md==1) CT=1;
    fprintf(stderr,"PIN mode %d centre A0=%d X0=%d mind=%d CT=%d\n",PIN,A0,X0,md,CT);
    int bb[2]; if(!addorbit(A0,bb)){ fprintf(stderr,"cannot place centre\n"); return 1; }
  }
  static int order[1024]; for(int i=0;i<V;i++) order[i]=i;
  for(int i=V-1;i>0;i--){int j=rnd()%(i+1);int z=order[i];order[i]=order[j];order[j]=z;}
  int buf[2]; for(int i=0;i<V;i++) addorbit(order[i],buf);
  t0=now(); long long props=0;   double E=beta*PEN(nv-ne+cycflag)-nv-CB*cycflag; int bestv=0; double tbv=0;
  static int remd[1024], addd[1024], cand[64];
  while(1){
    if((props&1023)==0 && now()-t0>tl) break;
    props++;
    if(T1>0 && (props&255)==0){ double fr=fmod((double)props,PER)/PER; if(VERB&&fr<lastfr) fprintf(stderr,"cyc c=%d v=%d\n",nv-ne+cycflag,nv); lastfr=fr; T=Tstart+(T1-Tstart)*fr; }
    int d=dmin+rnd()%(dmax-dmin+1); int mask=0; while(__builtin_popcount(mask)<d) mask|=1<<(rnd()%N);
    int base=rnd()%V & ~mask; int nc=0;
    for(int s=mask;;s=(s-1)&mask){ cand[nc++]=base|s; if(!s) break; }
    int nr=0,na=0,oflag=cycflag,ocv=cycv;
    for(int k=0;k<nc;k++){int u=cand[k]; if(PIN&&(u==A0||u==sig[A0])) continue; if(occ[u]){ remv(u); remd[nr++]=u; } int w=sig[u]; if(w!=u&&occ[w]){remv(w); remd[nr++]=w;} }
    if(cycflag && !(occ[cycv]&&iscycle(cycv))) cycflag=0;
    for(int k=nc-1;k>0;k--){int j=rnd()%(k+1);int z=cand[k];cand[k]=cand[j];cand[j]=z;}
    int singles_first = MU>0 && (rnd()&3)==0, ns = MU>0 ? (int)(rnd()%3) : 0;
    for(int ph=0;ph<2;ph++){
      if((ph==0)==(singles_first!=0)){ /* asymmetric phase */
        if(ns>0){ static int c2[128]; int n2=0; for(int k=0;k<nc;k++){ c2[n2++]=cand[k]; if(sig[cand[k]]!=cand[k]) c2[n2++]=sig[cand[k]]; }
          for(int k=n2-1;k>0;k--){int j=rnd()%(k+1);int z=c2[k];c2[k]=c2[j];c2[j]=z;}
          for(int k=0;k<n2&&ns>0;k++){ int u=c2[k]; if(!occ[u]&&deg[u]>=1&&addsingle(u)){ addd[na++]=u; ns--; } } }
      } else {
    { int ch=1; while(ch){ ch=0; for(int k=0;k<nc;k++){int u=cand[k]; if(!occ[u]&&(deg[u]>=1||deg[sig[u]]>=1)){int m=addorbit(u,buf); for(int q=0;q<m;q++) addd[na++]=buf[q]; if(m) ch=1;}} }
      for(int k=0;k<nc;k++){int u=cand[k]; if(occ[u]) continue; int m=addorbit(u,buf); if(!m) continue; for(int q=0;q<m;q++) addd[na++]=buf[q];
        ch=1; while(ch){ ch=0; for(int k2=0;k2<nc;k2++){int w=cand[k2]; if(!occ[w]&&(deg[w]>=1||deg[sig[w]]>=1)){int m2=addorbit(w,buf); for(int q=0;q<m2;q++) addd[na++]=buf[q]; if(m2) ch=1;}} } } }
      }
    }
    double En=beta*PEN(nv-ne+cycflag)-nv-CB*cycflag, dE=En-E;
    if(dE<=0 || urand()<exp(-dE/T)){ E=En; }
    else { for(int k=na-1;k>=0;k--) remv(addd[k]); for(int k=nr-1;k>=0;k--) addv(remd[k]); cycflag=oflag; cycv=ocv; na=nr=0; }
    int c=nv-ne+cycflag; if(cycflag&&c==1&&nv>=CMIN&&(na||nr)) trycoil();
    if(c==CT&&!cycflag){ if(nv>bestv){bestv=nv;tbv=now()-t0; fprintf(stderr,"t %.1f v %d\n",tbv,bestv);} if(PIN){ if(nv>=VMIN&&(na||nr)) pinjoin(); } else if(CT==2 && nv>=VMIN && (na||nr)) tryjoin2(); else if(CT==1 && nv+3>=REP && (na||nr)) report1(); }
    if(MU>0 && c==2 && nd==0 && nv>bestv){ bestv=nv; tbv=now()-t0; }
    if(MU>0 && c==2 && nv+5>=REP && (na||nr)) tryjoin2();
  }
  fprintf(stderr,"END nrep1=%ld nd=%d best1=%d njoin=%ld bestpin=%d tpin=%.0f coils=%ld bestcoil=%d bestcut=%d nv=%d c=%d seed=%llu perm_x=%d bestv=%d tbv=%.0f bestjoin=%d tjoin=%.0f time=%.0f props=%lld rate=%.0f\n",nrep1,nd,best1,njoin,bestpin,tpin,ncoil,bestcoil,bestcut,nv,nv-ne+cycflag,seed,tx,bestv,tbv,bestjoin,tjoin,now()-t0,props,props/(now()-t0));
  return 0;
}
