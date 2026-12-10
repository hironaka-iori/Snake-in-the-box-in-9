/* NRPA (Rosin 2011) for snake-in-the-box in Q_n.
 * Snake = sequence of coordinate flips from vertex 0, first two flips fixed to 0,1.
 * Policy codes (-c MODE):
 *   0: (vertex, dir)                       n*2^n codes
 *   1: (last K flips, dir)                 hashed
 *   2: (vertex, last flip, dir)            hashed
 *   3: (vertex, dir) + (last K flips,dir)  sum of two weights
 * Pruning: moves into an immediate dead end are avoided when another move exists (-d).
 * -b BETA: add BETA*log(size of free region reachable from the new vertex) to the logit.
 * Output: BEST lines with vertex lists; every snake >= REPORT edges logged (deduped by hash). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <time.h>
#define MAXN 10
#define MAXV (1<<MAXN)
#define MAXLEN 400
#define TBITS 16
#define TSIZE (1<<TBITS)
static int N, V, MODE=0, K=3, DEADPRUNE=1, REPORT=190, ITER=100, LEVEL=3;
static int NMCS=0; static double ALPHA=1.0, BETA=0.0, GAMMA=0.0;
static uint64_t rng;
static inline uint64_t rnd(void){ rng^=rng<<13; rng^=rng>>7; rng^=rng<<17; return rng; }
static inline double urand(void){ return (rnd()>>11)*(1.0/9007199254740992.0); }
typedef struct { int len; unsigned char dir[MAXLEN]; int nleg[MAXLEN]; int legc[MAXLEN][MAXN*2]; int chosen[MAXLEN][2]; } Seq;
/* codes per step: up to 2 code ids per move (mode 3). legc stores codes of legal moves, 2 per move */
static int ncodes;
static inline uint32_t hsh(uint64_t x){ x^=x>>33; x*=0xff51afd7ed558ccdULL; x^=x>>33; x*=0xc4ceb9fe1a85ec53ULL; x^=x>>33; return (uint32_t)(x&(TSIZE-1)); }
static void codes_of(int v, const unsigned char*dir, int len, int d, int*c){
  uint64_t h=0; int k;
  switch(MODE){
  case 0: c[0]=v*N+d; c[1]=-1; break;
  case 1: h=d+1; for(k=1;k<=K && len-k>=0;k++) h=h*16+dir[len-k]+1; c[0]=hsh(h); c[1]=-1; break;
  case 2: h=((uint64_t)v*16+(len>0?dir[len-1]+1:0))*16+d; c[0]=hsh(h|(1ULL<<40)); c[1]=-1; break;
  case 3: c[0]=v*N+d; h=d+1; for(k=1;k<=K && len-k>=0;k++) h=h*16+dir[len-k]+1; c[1]=hsh(h)|0; break;
  }
}
/* mode 3: second code lives in table offset */
static double *POLBASE; /* not used */
static inline double polw(const double*pol,const int*c){ double s=pol[c[0]]; if(c[1]>=0) s+=pol[V*N + c[1]]; return s; }
/* playout state */
static int visited[MAXV], forb[MAXV];
static uint64_t blk[MAXV/64]; /* blocked = visited or forbidden */
static inline void setblk(int x){ blk[x>>6]|=1ULL<<(x&63); }
static const uint64_t MSK[6]={0x5555555555555555ULL,0x3333333333333333ULL,0x0F0F0F0F0F0F0F0FULL,0x00FF00FF00FF00FFULL,0x0000FFFF0000FFFFULL,0x00000000FFFFFFFFULL};
static int region_bits(int w, const uint64_t*bl){
  int W=(V+63)/64; uint64_t R[MAXV/64], NR[MAXV/64]; memset(R,0,sizeof(uint64_t)*W); R[w>>6]=1ULL<<(w&63);
  uint64_t lastmask = (V>=64)? ~0ULL : ((1ULL<<V)-1);
  for(;;){
    for(int i=0;i<W;i++) NR[i]=R[i];
    for(int d=0;d<N;d++){
      if(d<6){ int sh=1<<d; for(int i=0;i<W;i++){ uint64_t x=R[i]; NR[i]|=((x&MSK[d])<<sh)|((x>>sh)&MSK[d]); } }
      else { int st=1<<(d-6); for(int i=0;i<W;i++) NR[i]|=R[i^st]; }
    }
    int ch=0;
    for(int i=0;i<W;i++){ uint64_t y=(NR[i]&~bl[i])|R[i]; if(V<64) y&=lastmask; if(y!=R[i]){ch=1; R[i]=y;} }
    if(!ch) break;
  }
  int c=0; for(int i=0;i<W;i++) c+=__builtin_popcountll(R[i]); return c;
}
static int region_size(int w, int stamp){
  static int seen[MAXV], st[MAXV]; static int gen=0; gen++;
  int sp=0, cnt=0; st[sp++]=w; seen[w]=gen;
  while(sp){ int x=st[--sp]; cnt++; for(int d=0;d<N;d++){int y=x^(1<<d); if(seen[y]!=gen && !visited[y] && !forb[y]){seen[y]=gen; st[sp++]=y;}}}
  (void)stamp; return cnt;
}
static unsigned char bestdir[MAXLEN]; static int bestlen=-1;
static long long nplayouts=0;
static FILE*lfp; static uint64_t seenh[1<<20];
static void report(const unsigned char*dir,int len){
  /* hash canonical transition seq (relabel by first use, both directions) */
  unsigned char a[MAXLEN],b[MAXLEN]; int lab[MAXN],i;
  for(i=0;i<N;i++)lab[i]=-1; int nl=0; for(i=0;i<len;i++){ if(lab[dir[i]]<0)lab[dir[i]]=nl++; a[i]=lab[dir[i]]; }
  for(i=0;i<N;i++)lab[i]=-1; nl=0; for(i=0;i<len;i++){ int t=dir[len-1-i]; if(lab[t]<0)lab[t]=nl++; b[i]=lab[t]; }
  unsigned char*c = memcmp(a,b,len)<=0? a:b; uint64_t h=1469598103934665603ULL; for(i=0;i<len;i++){h^=c[i]; h*=1099511628211ULL;}
  uint32_t slot=h&((1<<20)-1); while(seenh[slot] && seenh[slot]!=h) slot=(slot+1)&((1<<20)-1);
  if(seenh[slot]==h) return; seenh[slot]=h;
  int v=0; fprintf(lfp,"SNAKE %d :",len); fprintf(lfp," 0"); for(i=0;i<len;i++){ v^=1<<dir[i]; fprintf(lfp," %d",v);} fprintf(lfp,"\n"); fflush(lfp);
}
static const unsigned char*PRE=0; static int PLEN=0; static int LEGAL[MAXN], NLEGAL=-1;
static void playout(const double*pol, Seq*s){
  memset(visited,0,sizeof(int)*V); memset(forb,0,sizeof(int)*V); memset(blk,0,sizeof(blk));
  int v=0; visited[0]=1; setblk(0); int len=0;
  /* fixed prefix 0,1 */
  for(int p=0;p<2;p++){ int d=p; int w=v^(1<<d); for(int e=0;e<N;e++){int x=v^(1<<e); if(x!=w){ forb[x]++; setblk(x);} } v=w; visited[v]=1; setblk(v); s->dir[len]=d; s->nleg[len]=0; len++; }
  int cand[MAXN], cc[MAXN][2]; double wt[MAXN];
  for(;;){
    int nc=0;
    for(int d=0;d<N;d++){ int w=v^(1<<d); if(visited[w]||forb[w]) continue; cand[nc++]=d; }
    if(!nc) break;
    /* dead-end pruning: a move to w is a dead end if w has no free neighbour after the move */
    int live[MAXN], nlive=0;
    if(DEADPRUNE && nc>1){
      for(int i=0;i<nc;i++){ int w=v^(1<<cand[i]); int ok=0;
        for(int e=0;e<N && !ok;e++){ int y=w^(1<<e); if(y==v||visited[y]||forb[y]) continue;
          /* y must not be adjacent to v (it would be forbidden after move) */
          if(__builtin_popcount(y^v)==1) continue; ok=1; }
        live[i]=ok; nlive+=ok; }
      if(nlive>0 && nlive<nc){ int m=0; for(int i=0;i<nc;i++) if(live[i]) cand[m++]=cand[i]; nc=m; }
    }
    if(len==PLEN && NLEGAL==-2){ NLEGAL=nc; for(int i=0;i<nc;i++) LEGAL[i]=cand[i]; break; }
    if(len<PLEN){ int d=PRE[len], w=v^(1<<d); s->nleg[len]=0;
      for(int e=0;e<N;e++){int x=v^(1<<e); if(x!=w){ forb[x]++; setblk(x);} }
      v=w; visited[v]=1; setblk(v); s->dir[len++]=d; continue; }
    double z=0, mx=-1e300;
    for(int i=0;i<nc;i++){ codes_of(v,s->dir,len,cand[i],cc[i]); wt[i]=polw(pol,cc[i]); }
    if(GAMMA!=0 && nc>1){
      for(int i=0;i<nc;i++){ int w=v^(1<<cand[i]), t=0;
        for(int e=0;e<N;e++){ int y=w^(1<<e); if(y!=v && (visited[y]||forb[y])) t++; }
        wt[i]+=GAMMA*t; }
    }
    if(BETA>0 && nc>1){
      uint64_t bl[MAXV/64]; memcpy(bl,blk,sizeof(blk));
      for(int e=0;e<N;e++){ int x=v^(1<<e); bl[x>>6]|=1ULL<<(x&63); } /* after leaving v all its neighbours are blocked */
      for(int i=0;i<nc;i++){ int w=v^(1<<cand[i]);
        int r=region_bits(w,bl); /* w itself counted (it is in bl but seeded) */
        wt[i]+=BETA*log((double)r); }
    }
    for(int i=0;i<nc;i++) if(wt[i]>mx) mx=wt[i];
    for(int i=0;i<nc;i++){ wt[i]=exp(wt[i]-mx); z+=wt[i]; }
    double r=urand()*z; int k=0; while(k<nc-1 && (r-=wt[k])>0) k++;
    s->nleg[len]=nc; for(int i=0;i<nc;i++){ s->legc[len][2*i]=cc[i][0]; s->legc[len][2*i+1]=cc[i][1]; }
    s->chosen[len][0]=cc[k][0]; s->chosen[len][1]=cc[k][1];
    int d=cand[k], w=v^(1<<d);
    for(int e=0;e<N;e++){int x=v^(1<<e); if(x!=w){ forb[x]++; setblk(x);} }
    v=w; visited[v]=1; setblk(v); s->dir[len++]=d;
  }
  if(NLEGAL==-2){ NLEGAL=0; s->len=len; return; }
  s->len=len; nplayouts++;
  if(len>=REPORT) report(s->dir,len);
  if(len>bestlen){ bestlen=len; memcpy(bestdir,s->dir,len);
    int u=0; fprintf(lfp,"BEST %d t=%.1f p=%lld :",len,(double)clock()/CLOCKS_PER_SEC,nplayouts); fprintf(lfp," 0");
    for(int i=0;i<len;i++){u^=1<<bestdir[i]; fprintf(lfp," %d",u);} fprintf(lfp,"\n"); fflush(lfp); }
}
static int gidx[MAXLEN*MAXN*2]; static double gval[MAXLEN*MAXN*2];
static void adapt(double*pol, const Seq*s){
  /* gradient w.r.t. policy before the update (Rosin): collect, then apply */
  int ng=0;
  for(int t=0;t<s->len;t++){ int nc=s->nleg[t]; if(!nc) continue;
    double w[MAXN], z=0, mx=-1e300;
    for(int i=0;i<nc;i++){ int c[2]={s->legc[t][2*i],s->legc[t][2*i+1]}; w[i]=polw(pol,c); if(w[i]>mx)mx=w[i]; }
    for(int i=0;i<nc;i++){ w[i]=exp(w[i]-mx); z+=w[i]; }
    gidx[ng]=s->chosen[t][0]; gval[ng++]=ALPHA; if(s->chosen[t][1]>=0){ gidx[ng]=V*N+s->chosen[t][1]; gval[ng++]=ALPHA; }
    for(int i=0;i<nc;i++){ double g=ALPHA*w[i]/z; gidx[ng]=s->legc[t][2*i]; gval[ng++]=-g; if(s->legc[t][2*i+1]>=0){ gidx[ng]=V*N+s->legc[t][2*i+1]; gval[ng++]=-g; } }
  }
  for(int i=0;i<ng;i++) pol[gidx[i]]+=gval[i];
}
static double *polstack[8], *oldstack[8]; static Seq *seqstack[8], *tmpstack[8];
static int nrpa(int level, double*pol, Seq*out){
  if(level==0){ playout(pol,out); return out->len; }
  double*p=polstack[level]; memcpy(p,pol,sizeof(double)*ncodes);
  Seq*best=seqstack[level]; best->len=-1; Seq*cur=tmpstack[level];
  for(int i=0;i<ITER;i++){
    int sc=nrpa(level-1,p,cur);
    if(sc>=best->len){ Seq*t=best; best=cur; cur=t; seqstack[level]=best; tmpstack[level]=cur; }
    adapt(p,best);
  }
  memcpy(out,best,sizeof(Seq)); return best->len;
}
/* NMCS (Cazenave 2009) over the same heuristic playout with a zero policy */
static double *ZPOL;
static void legal_after(const unsigned char*pre,int plen, Seq*tmp){ PRE=pre; PLEN=plen; NLEGAL=-2; playout(ZPOL,tmp); PRE=0; PLEN=0; }
static int nmcs(int level, unsigned char*pre, int plen, Seq*best){
  /* best: in/out best complete sequence extending pre */
  Seq*tmp=malloc(sizeof(Seq)); best->len=-1;
  for(;;){
    legal_after(pre,plen,tmp); int nl=NLEGAL; int lg[MAXN]; for(int i=0;i<nl;i++) lg[i]=LEGAL[i]; NLEGAL=-1;
    if(nl==0){ if(plen>best->len){ best->len=plen; memcpy(best->dir,pre,plen);} break; }
    for(int i=0;i<nl;i++){
      pre[plen]=lg[i];
      if(level<=1){ PRE=pre; PLEN=plen+1; playout(ZPOL,tmp); PRE=0; PLEN=0; }
      else nmcs(level-1,pre,plen+1,tmp);
      if(tmp->len>best->len){ best->len=tmp->len; memcpy(best->dir,tmp->dir,tmp->len); }
    }
    pre[plen]=best->dir[plen]; plen++;
  }
  free(tmp); return best->len;
}
int main(int argc,char**argv){
  N=9; uint64_t seed=time(NULL); double tlim=1e18; const char*lp="nrpa.log";
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"-n"))N=atoi(argv[++i]); else if(!strcmp(argv[i],"-l"))LEVEL=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-i"))ITER=atoi(argv[++i]); else if(!strcmp(argv[i],"-c"))MODE=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-k"))K=atoi(argv[++i]); else if(!strcmp(argv[i],"-d"))DEADPRUNE=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-b"))BETA=atof(argv[++i]); else if(!strcmp(argv[i],"-g"))GAMMA=atof(argv[++i]); else if(!strcmp(argv[i],"-a"))ALPHA=atof(argv[++i]);
    else if(!strcmp(argv[i],"-s"))seed=strtoull(argv[++i],0,10); else if(!strcmp(argv[i],"-r"))REPORT=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-t"))tlim=atof(argv[++i]); else if(!strcmp(argv[i],"-o"))lp=argv[++i]; else if(!strcmp(argv[i],"-m"))NMCS=atoi(argv[++i]);
  }
  V=1<<N; rng=seed*2654435761ULL+88172645463325252ULL; for(int i=0;i<10;i++)rnd();
  ncodes = V*N + ((MODE==1||MODE==2)? 0:0) + TSIZE; /* table: [0,V*N) vertex codes, then hashed */
  if(MODE==1||MODE==2) ncodes=TSIZE; 
  lfp=fopen(lp,"a"); fprintf(lfp,"# n=%d level=%d iter=%d mode=%d K=%d dead=%d beta=%g gamma=%g alpha=%g seed=%llu\n",N,LEVEL,ITER,MODE,K,DEADPRUNE,BETA,GAMMA,ALPHA,(unsigned long long)seed); fflush(lfp);
  for(int l=0;l<8;l++){ polstack[l]=malloc(sizeof(double)*ncodes); oldstack[l]=malloc(sizeof(double)*ncodes); seqstack[l]=malloc(sizeof(Seq)); tmpstack[l]=malloc(sizeof(Seq)); }
  double*pol=calloc(ncodes,sizeof(double)); Seq*out=malloc(sizeof(Seq));
  int run=0; ZPOL=calloc(ncodes,sizeof(double));
  if(NMCS){ unsigned char pre[MAXLEN]; pre[0]=0; pre[1]=1;
    while((double)clock()/CLOCKS_PER_SEC < tlim){ int sc=nmcs(LEVEL,pre,2,out); run++;
      fprintf(lfp,"RUN %d nmcs level=%d score=%d best=%d t=%.1f playouts=%lld\n",run,LEVEL,sc,bestlen,(double)clock()/CLOCKS_PER_SEC,nplayouts); fflush(lfp);} return 0; }
  while((double)clock()/CLOCKS_PER_SEC < tlim){
    memset(pol,0,sizeof(double)*ncodes);
    int sc=nrpa(LEVEL,pol,out); run++;
    fprintf(lfp,"RUN %d level=%d score=%d best=%d t=%.1f playouts=%lld\n",run,LEVEL,sc,bestlen,(double)clock()/CLOCKS_PER_SEC,nplayouts); fflush(lfp);
  }
  return 0;
}
