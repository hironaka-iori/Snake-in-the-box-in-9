/* orbsnake: soft-symmetry snakepit annealing under an automorphism g(x)=P(x)^mask of ANY order.
 * State: induced linear forest S of Q_n. Energy E = beta*(c-1) - |S| + mu*|D|,
 * c = components, D = {x in S : g(x) not in S}.
 * Move: random subcube Q (dim dmin..dmax); remove S on Q, g(Q), ..., g^{K-1}(Q); refill greedily by
 * whole g-orbits touching fragments (then any orbit), then up to NS single vertices; Metropolis.
 * When S is one path with >= REPORT-3 edges: extend both ends exhaustively (depth<=4), check, log.
 * usage: orbsnake -n 9 -perm p0,..,p8 -x mask -s seed -t secs [-mu 0.5 -b 2 -T 0.6 -T1 0.2 -per 2e6
 *        -dmin 2 -dmax 4 -ns 2 -r 191 -o out]   */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define MV 1024
static int N=9,V,perm[16],tx=0,K;
static int gm[MV], orb[MV][64], osz[MV];
static unsigned char occ[MV]; static int deg[MV]; static int nv=0,ne=0,nd=0;
static unsigned long long s4[4];
static unsigned long long rotl(unsigned long long x,int k){return (x<<k)|(x>>(64-k));}
static unsigned long long rnd(void){unsigned long long r=rotl(s4[1]*5,7)*9,t=s4[1]<<17;s4[2]^=s4[0];s4[3]^=s4[1];s4[1]^=s4[2];s4[0]^=s4[3];s4[2]^=t;s4[3]=rotl(s4[3],45);return r;}
static double urand(void){return (rnd()>>11)*(1.0/9007199254740992.0);}
static double now(void){struct timespec ts;clock_gettime(CLOCK_MONOTONIC,&ts);return ts.tv_sec+1e-9*ts.tv_nsec;}
static int ginv[MV];
static void addv(int u){ occ[u]=1; nv++; ne+=deg[u]; for(int i=0;i<N;i++) deg[u^(1<<i)]++;
  if(!occ[gm[u]]) nd++; int p=ginv[u]; if(p!=u && occ[p]) nd--; }
static void remv(int u){ if(!occ[gm[u]]) nd--; int p=ginv[u]; if(p!=u && occ[p]) nd++;
  occ[u]=0; nv--; ne-=deg[u]; for(int i=0;i<N;i++) deg[u^(1<<i)]--; }
static int recount(void){int d=0; for(int x=0;x<V;x++) if(occ[x]&&!occ[gm[x]]) d++; return d;}
/* is there a path between a and b within S (both occupied, forest) */
static int connected(int a,int b){
  int prev=-1,cur=a,steps=0;
  /* a has deg<=1 or 2: walk both directions */
  for(int dir=0;dir<2;dir++){
    prev=-1;cur=a; int first=1; int skip=-1;
    if(dir==1){ /* second direction: start by a different neighbour */ int cntn=0; for(int i=0;i<N;i++){int w=a^(1<<i); if(occ[w]){ if(cntn==1){skip=w;} cntn++;}} if(cntn<2) break; }
    while(1){ int nx=-1; for(int i=0;i<N;i++){int w=cur^(1<<i); if(occ[w]&&w!=prev){ if(first&&dir==0){nx=w;break;} if(first&&dir==1){ if(w==skip){nx=w;break;} else continue;} nx=w;break;}}
      first=0; if(nx<0) break; if(nx==b) return 1; prev=cur;cur=nx; if(++steps>2*V) return 1; }
  }
  return 0;
}
static int canadd(int u){
  if(occ[u]||deg[u]>2) return 0;
  int nb[16],k=0; for(int i=0;i<N;i++){int w=u^(1<<i); if(occ[w]){ if(deg[w]>=2) return 0; nb[k++]=w; }}
  if(k==2 && connected(nb[0],nb[1])) return 0;
  return 1;
}
static int addorbit(int u,int*buf){ int m=0;
  for(int q=0;q<osz[u];q++){int x=orb[u][q]; if(!canadd(x)){ for(int r=m-1;r>=0;r--) remv(buf[r]); return 0;} addv(x); buf[m++]=x; }
  return m; }
static double BETA=2,MU=0.5,T0=0.6,T1=0.2,PER=2e6; static int DMIN=2,DMAX=4,NS=2,REPORT=191; static FILE*out;
static int bestlen=0;
/* extract path, extend, check, report */
static int pathbuf[MV], pl;
static int ext_best[MV], ebl; static int work[MV];
static unsigned char used[MV]; static int ucnt[MV];
static void extdfs(int*seq,int len,int depth,int*bestseq,int*bestl){
  if(len>*bestl){*bestl=len; memcpy(bestseq,seq,sizeof(int)*len);}
  if(depth==0) return;
  int e=seq[len-1];
  for(int i=0;i<N;i++){int w=e^(1<<i); if(used[w]||ucnt[w]!=1) continue;
    used[w]=1; for(int j=0;j<N;j++) ucnt[w^(1<<j)]++; seq[len]=w;
    extdfs(seq,len+1,depth-1,bestseq,bestl);
    used[w]=0; for(int j=0;j<N;j++) ucnt[w^(1<<j)]--; }
}
static int checkpath(int*s,int L){ for(int i=0;i<L;i++) for(int j=i+1;j<L;j++){int d=__builtin_popcount(s[i]^s[j]); if(d==0) return 0; if((d==1)!=(j==i+1)) return 0;} return 1; }
static void report(void){
  int st=-1; for(int x=0;x<V;x++) if(occ[x]&&deg[x]<=1){st=x;break;} if(st<0) return;
  pl=0; int prev=-1,cur=st; while(1){ pathbuf[pl++]=cur; int nx=-1; for(int i=0;i<N;i++){int w=cur^(1<<i); if(occ[w]&&w!=prev){nx=w;break;}} if(nx<0) break; prev=cur;cur=nx; }
  if(pl!=nv) return;
  memset(used,0,V); memset(ucnt,0,sizeof(int)*V);
  for(int i=0;i<pl;i++){used[pathbuf[i]]=1; for(int j=0;j<N;j++) ucnt[pathbuf[i]^(1<<j)]++;}
  static int seq[MV],bs[MV]; int bl; 
  /* extend tail */
  memcpy(seq,pathbuf,sizeof(int)*pl); bl=pl; extdfs(seq,pl,4,bs,&bl);
  /* apply, then reverse and extend head */
  int L=bl; static int s2[MV]; for(int i=0;i<L;i++) s2[i]=bs[L-1-i];
  for(int i=pl;i<L;i++){used[bs[i]]=1; for(int j=0;j<N;j++) ucnt[bs[i]^(1<<j)]++;}
  memcpy(seq,s2,sizeof(int)*L); int bl2=L; extdfs(seq,L,4,bs,&bl2);
  int E=bl2-1;
  if(E>=REPORT || E>bestlen){ if(E>bestlen) bestlen=E;
    if(E>=REPORT-1 && checkpath(bs,bl2)){ fprintf(out,"BEST %d nd=%d :",E,nd); for(int i=0;i<bl2;i++) fprintf(out," %d",bs[i]); fprintf(out,"\n"); fflush(out);} }
}
int main(int argc,char**argv){
  long long seed=1; double secs=60; const char*on=NULL;
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"-n")) N=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-perm")){ char*s=argv[++i]; for(int c=0;c<16&&*s;c++){perm[c]=strtol(s,&s,10); if(*s==',')s++;} }
    else if(!strcmp(argv[i],"-x")) tx=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-s")) seed=atoll(argv[++i]);
    else if(!strcmp(argv[i],"-t")) secs=atof(argv[++i]);
    else if(!strcmp(argv[i],"-mu")) MU=atof(argv[++i]);
    else if(!strcmp(argv[i],"-b")) BETA=atof(argv[++i]);
    else if(!strcmp(argv[i],"-T")) T0=atof(argv[++i]);
    else if(!strcmp(argv[i],"-T1")) T1=atof(argv[++i]);
    else if(!strcmp(argv[i],"-per")) PER=atof(argv[++i]);
    else if(!strcmp(argv[i],"-dmin")) DMIN=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-dmax")) DMAX=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-ns")) NS=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-r")) REPORT=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-o")) on=argv[++i];
  }
  V=1<<N; out=on?fopen(on,"a"):stdout;
  s4[0]=seed*0x9E3779B97F4A7C15ULL+1; s4[1]=seed^0xdeadbeef; s4[2]=77; s4[3]=seed*31+5; for(int i=0;i<50;i++) rnd();
  for(int x=0;x<V;x++){int y=0; for(int c=0;c<N;c++) if(x>>c&1) y|=1<<perm[c]; gm[x]=y^tx; ginv[gm[x]]=x;}
  K=1; for(int x=0;x<V;x++){ int k=0,y=x; do{ orb[x][k++]=y; y=gm[y]; }while(y!=x && k<64); osz[x]=k; if(k>K)K=k; }
  /* disallow orbits that are not independent sets with distance>=2 within themselves? keep generic */
  double E=0; long long it=0; double t0=now();
  static int cand[MV], remd[4*MV], addd[4*MV], buf[64]; static unsigned char inq[MV];
  int lastrep=-1;
  while(1){
    if((it&255)==0 && now()-t0>secs) break;
    double ph=fmod((double)it,PER)/PER; double T=T0*pow(T1/T0,ph);
    it++;
    int d=DMIN+rnd()%(DMAX-DMIN+1); int base=rnd()%V; int free_=0; 
    for(int k=0;k<d;){int b=1<<(rnd()%N); if(!(free_&b)){free_|=b;k++;}}
    base&=~free_;
    int nc=0; memset(inq,0,V);
    for(int sub=free_;;sub=(sub-1)&free_){ int x=base|sub; for(int q=0;q<osz[x];q++){int y=orb[x][q]; if(!inq[y]){inq[y]=1;cand[nc++]=y;}} if(sub==0) break; }
    double Eold=BETA*((nv-ne)-1)-nv+MU*nd;
    int nr=0,na=0;
    for(int k=0;k<nc;k++){int u=cand[k]; if(occ[u]){remv(u);remd[nr++]=u;}}
    /* shuffle cand */
    for(int k=nc-1;k>0;k--){int j=rnd()%(k+1); int t=cand[k];cand[k]=cand[j];cand[j]=t;}
    int ch=1; while(ch){ch=0; for(int k=0;k<nc;k++){int u=cand[k]; if(!occ[u]){ int touch=0; for(int q=0;q<osz[u]&&!touch;q++){int y=orb[u][q]; if(deg[y]>=1) touch=1;} if(touch){int m=addorbit(u,buf); for(int q=0;q<m;q++) addd[na++]=buf[q]; if(m) ch=1;}}}}
    for(int k=0;k<nc;k++){int u=cand[k]; if(!occ[u]){int m=addorbit(u,buf); for(int q=0;q<m;q++) addd[na++]=buf[q];}}
    ch=1; while(ch){ch=0; for(int k=0;k<nc;k++){int u=cand[k]; if(!occ[u]){ int touch=0; for(int q=0;q<osz[u]&&!touch;q++){int y=orb[u][q]; if(deg[y]>=1) touch=1;} if(touch){int m=addorbit(u,buf); for(int q=0;q<m;q++) addd[na++]=buf[q]; if(m) ch=1;}}}}
    int ns=rnd()%(NS+1);
    for(int k=0;k<nc&&ns>0;k++){int u=cand[k]; if(!occ[u]&&deg[u]>=1&&canadd(u)){addv(u);addd[na++]=u;ns--;}}
    double Enew=BETA*((nv-ne)-1)-nv+MU*nd;
    if(Enew<=Eold || urand()<exp(-(Enew-Eold)/T)){
      if(nv-ne==1 && nv>=REPORT-3){ report(); }
    } else {
      for(int k=na-1;k>=0;k--) remv(addd[k]);
      for(int k=0;k<nr;k++) addv(remd[k]);
    }
    if((it&0xfffff)==0){ int r=recount(); if(r!=nd){fprintf(stderr,"nd drift %d vs %d\n",nd,r); nd=r;} }
  }
  fprintf(stderr,"done it=%lld best=%d nv=%d c=%d nd=%d\n",it,bestlen,nv,nv-ne,nd);
  printf("FINAL %d\n",bestlen);
}
