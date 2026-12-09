/* sym2: G-invariant snakepit annealing for involutions WITHOUT a centre (translation type).
 * Derived from sym.c (which requires a centre, i.e. snakes reversed by sigma).  Here sigma is a
 * fixed-point-free involution with min |x ^ sigma(x)| >= 2, so an invariant induced linear forest
 * has an even number of components; the target is c = CT = 2: a path P and its disjoint,
 * non-adjacent image sigma(P).  Bank analysis: 18 archived 191s are exactly such a pair with
 * 95 + 95 vertices, one asymmetric connector vertex and one asymmetric end vertex.
 * Energy E = beta*|c-CT| - v.  Whenever c == CT and v >= VMIN the two paths are joined
 * asymmetrically (trim <= 2 at the joined ends, 1- or 2-vertex connector, exhaustive end
 * extension); joined snakes with >= REPORT edges are checked pairwise and written to OUT.
 * usage: sym2 -n 9 -s SEED -t secs -perm p0,..,p8 -x mask [-b beta] [-T temp] [-dmin 2 -dmax 4]
 *             [-c CT] [-vmin VMIN] [-r REPORT] [-o out]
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
static int nv=0, ne=0;
static int applys(int x){int y=0;for(int i=0;i<N;i++) if(x>>i&1) y|=1<<perm[i]; return y^tx;}
static double now(void){struct timespec ts;clock_gettime(CLOCK_MONOTONIC,&ts);return ts.tv_sec+1e-9*ts.tv_nsec;}
static void addv(int u){occ[u]=1;nv++;ne+=deg[u];for(int i=0;i<N;i++)deg[u^(1<<i)]++;}
static void remv(int u){occ[u]=0;nv--;ne-=deg[u];for(int i=0;i<N;i++)deg[u^(1<<i)]--;}
/* walk component of u; returns 1 if it is a cycle */
static int iscycle(int u){
  if(deg[u]!=2) return 0;
  int prev=-1,cur=u,steps=0;
  while(1){ int nx=-1; for(int i=0;i<N;i++){int w=cur^(1<<i); if(occ[w]&&w!=prev){nx=w;break;}}
    if(nx<0) return 0; if(deg[nx]<2) return 0; prev=cur;cur=nx; if(cur==u) return 1; if(++steps>V) return 0; }
}
/* try to add orbit of u; returns number added (0 if invalid) */
static int addorbit(int u,int*buf){
  int a=u,b=sig[u]; if(occ[a]||occ[b]) return 0;
  addv(a); if(b!=a) addv(b);
  int ok=1; int vs[2]={a,b}; int m=(b!=a)?2:1;
  for(int k=0;k<m&&ok;k++){int x=vs[k]; if(deg[x]>2) ok=0; for(int i=0;i<N&&ok;i++){int w=x^(1<<i); if(occ[w]&&deg[w]>2) ok=0;}}
  if(ok) for(int k=0;k<m&&ok;k++) if(iscycle(vs[k])) ok=0;
  if(!ok){ if(b!=a) remv(b); remv(a); return 0; }
  buf[0]=a; if(m==2) buf[1]=b; return m;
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
static int CT=2, VMIN=184, REP=191, bestjoin=0; static double tjoin=0; static unsigned long long SEED;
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
    /* A ends at its join end (last element), B starts at its join end */
    for(int i=0;i<len[0];i++) A[i]=fa?comp[0][len[0]-1-i]:comp[0][i];
    for(int i=0;i<len[1];i++) B[i]=fb?comp[1][len[1]-1-i]:comp[1][i];
    int ea=A[la-1], eb=B[tb]; int dd=__builtin_popcount(ea^eb); if(dd<2||dd>3) continue;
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
int main(int argc,char**argv){
  unsigned long long seed=1; double tl=600,beta=4,T=0.65; int dmin=2,dmax=4,rmin=191; const char*on=NULL; const char*ps=NULL; int xset=0;
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"-n")) N=atoi(argv[++i]); else if(!strcmp(argv[i],"-s")) seed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-t")) tl=atof(argv[++i]); else if(!strcmp(argv[i],"-b")) beta=atof(argv[++i]);
    else if(!strcmp(argv[i],"-T")) T=atof(argv[++i]); else if(!strcmp(argv[i],"-dmin")) dmin=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-dmax")) dmax=atoi(argv[++i]); else if(!strcmp(argv[i],"-r")) rmin=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-o")) on=argv[++i]; else if(!strcmp(argv[i],"-perm")) ps=argv[++i];
    else if(!strcmp(argv[i],"-x")) {tx=atoi(argv[++i]); xset=1;}
    else if(!strcmp(argv[i],"-c")) CT=atoi(argv[++i]); else if(!strcmp(argv[i],"-vmin")) VMIN=atoi(argv[++i]);
  }
  SEED=seed; REP=rmin; V=1<<N; rs[0]=seed*0x9E3779B97F4A7C15ULL+1; rs[1]=seed^0xD1B54A32D192ED03ULL; rs[2]=0x1234567; rs[3]=seed*7+3; for(int i=0;i<20;i++) rnd();
  out=on?fopen(on,"a"):stdout;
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
  static int order[1024]; for(int i=0;i<V;i++) order[i]=i;
  for(int i=V-1;i>0;i--){int j=rnd()%(i+1);int z=order[i];order[i]=order[j];order[j]=z;}
  int buf[2]; for(int i=0;i<V;i++) addorbit(order[i],buf);
  t0=now(); long long props=0; double E=beta*fabs(nv-ne-(double)CT)-nv; int bestv=0; double tbv=0;
  static int remd[1024], addd[1024], cand[64];
  while(1){
    if((props&1023)==0 && now()-t0>tl) break;
    props++;
    int d=dmin+rnd()%(dmax-dmin+1); int mask=0; while(__builtin_popcount(mask)<d) mask|=1<<(rnd()%N);
    int base=rnd()%V & ~mask; int nc=0;
    for(int s=mask;;s=(s-1)&mask){ cand[nc++]=base|s; if(!s) break; }
    int nr=0,na=0;
    for(int k=0;k<nc;k++){int u=cand[k]; if(occ[u]){ remv(u); remd[nr++]=u; int w=sig[u]; if(w!=u&&occ[w]){remv(w); remd[nr++]=w;} }}
    for(int pass=0;pass<2;pass++){
      for(int k=nc-1;k>0;k--){int j=rnd()%(k+1);int z=cand[k];cand[k]=cand[j];cand[j]=z;}
      for(int k=0;k<nc;k++){int m=addorbit(cand[k],buf); for(int q=0;q<m;q++) addd[na++]=buf[q];}
    }
    double En=beta*fabs(nv-ne-(double)CT)-nv, dE=En-E;
    if(dE<=0 || urand()<exp(-dE/T)){ E=En; }
    else { for(int k=na-1;k>=0;k--) remv(addd[k]); for(int k=nr-1;k>=0;k--) addv(remd[k]); }
    int c=nv-ne; if(c==CT){ if(nv>bestv){bestv=nv;tbv=now()-t0; fprintf(stderr,"t %.1f v %d\n",tbv,bestv);} if(CT==2 && nv>=VMIN && (dE!=0||na||nr)) tryjoin(); }
  }
  fprintf(stderr,"END nv=%d c=%d seed=%llu perm_x=%d bestv=%d tbv=%.0f bestjoin=%d tjoin=%.0f time=%.0f props=%lld rate=%.0f\n",nv,nv-ne,seed,tx,bestv,tbv,bestjoin,tjoin,now()-t0,props,props/(now()-t0));
  return 0;
}
