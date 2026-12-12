// chainw: exact fibre-chain search in Q_h x Q_m for a FIXED light walk (fibres may repeat).
// Segment k (k=0..K-1) is an induced path S_k of Q_h placed in fibre H[k]; H[k]^H[k+1] is one light bit.
// Induced-path conditions of the Q_{h+m} snake, for i<j:
//   H[i]==H[j]          : S_j avoids the closed Q_h-neighbourhood of S_i
//   H[i]~H[j], j==i+1   : end(S_i)=start(S_j) and S_i & S_j = {that point}
//   H[i]~H[j], j>i+1    : S_i & S_j = {}
// Bound: DP over partitions of unplaced positions into consecutive windows; a window costs
// min(exact window max M(window word), sum of per-position longest-induced-path bounds).
// Window maxima are computed recursively by the same search, cached by canonical word (file blocks_h<h>.txt).
// usage: chainw h m V word   (word = letters 0..m-1, the light axes; walk starts in fibre 0)
//        chainw h m V -e L shards shard   (enumerate canonical words of length L, decide each)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
typedef uint32_t u32; typedef uint64_t u64;
int h, m;
typedef struct{u32 mask; unsigned char end,len; unsigned char tr[16];} P;
P *pl[32]; int pn[32], pcap[32]; u32 NB[32]; int MAXP; u32 QMASK; u32 AXM[8];
static void addp(int s,u32 mask,int e,int len,unsigned char*tr){
  if(pn[s]==pcap[s]){pcap[s]=pcap[s]?pcap[s]*2:1024;pl[s]=realloc(pl[s],pcap[s]*sizeof(P));}
  P*p=&pl[s][pn[s]++];p->mask=mask;p->end=e;p->len=len;memcpy(p->tr,tr,16); if(len>MAXP)MAXP=len;
}
unsigned char trbuf[16];
static void gen(int s,int v,u32 used,u32 blk,int len){
  addp(s,used,v,len,trbuf);
  for(int i=0;i<h;i++){int w=v^(1<<i); if((blk|used)>>w&1)continue; trbuf[len-1]=i;
    gen(s,w,used|1u<<w,blk|NB[v]|1u<<v,len+1); trbuf[len-1]=0;}
}
static int cmpP(const void*a,const void*b){return ((P*)b)->len-((P*)a)->len;}
static u32 nbhd(u32 x){ u32 r=x; for(int k=0;k<h;k++){int s=1<<k; r|=((x&AXM[k])<<s)|((x>>s)&AXM[k]);} return r&QMASK; }
// longest induced path inside allowed set A (cached)
int lipbest;
static void lipdfs(int v,u32 used,u32 blk,int len,u32 A){
  if(len>lipbest)lipbest=len; if(lipbest>=MAXP) return;
  u32 avail=A&~blk&~used; if(len+__builtin_popcount(avail)<=lipbest) return;
  for(int i=0;i<h;i++){int w=v^(1<<i); if(!(avail>>w&1))continue; lipdfs(w,used|1u<<w,blk|NB[v]|1u<<v,len+1,A); if(lipbest>=MAXP)return;}
}
static int lip(u32 A){ lipbest=0; u32 r=A; while(r){int v=__builtin_ctz(r); r&=r-1; lipdfs(v,1u<<v,0,1,A); if(lipbest>=MAXP)break;} return lipbest; }
#define CB 24
u32 *ck; unsigned char *cv; unsigned ufill=0;
static int ubF(u32 F){
  if(!F) return MAXP;
  u64 hs=((u64)F*0x9E3779B97F4A7C15ULL)>>(64-CB);
  while(cv[hs]){ if(ck[hs]==F) return cv[hs]-1; hs=(hs+1)&((1u<<CB)-1);}
  int r=lip(~F&QMASK);
  if(++ufill > (3u<<(CB-2))){ memset(cv,0,1u<<CB); ufill=1; hs=((u64)F*0x9E3779B97F4A7C15ULL)>>(64-CB); } // keep load < 75%
  ck[hs]=F;cv[hs]=r+1; return r;
}
// ---- window max cache keyed by canonical word ----
#define MC 22
u64 *mkey; short *mval;
static u64 canonkey(const int*Hs,int k){
  u64 best=~0ULL;
  for(int rev=0;rev<2;rev++){ int lab[8];for(int i=0;i<8;i++)lab[i]=-1;int nl=0; u64 key=k;
    for(int t=0;t<k-1;t++){ int a=rev? Hs[k-1-t]^Hs[k-2-t] : Hs[t]^Hs[t+1]; int ax=__builtin_ctz(a);
      if(lab[ax]<0)lab[ax]=nl++; key=key*8+lab[ax]; }
    if(key<best)best=key; }
  return best;
}
static int mget(u64 key){u64 hs=(key*0x9E3779B97F4A7C15ULL)>>(64-MC); while(mkey[hs]){if(mkey[hs]==key)return mval[hs];hs=(hs+1)&((1<<MC)-1);}return -1;}
static void mput(u64 key,int v){u64 hs=(key*0x9E3779B97F4A7C15ULL)>>(64-MC); while(mkey[hs]&&mkey[hs]!=key)hs=(hs+1)&((1<<MC)-1); mkey[hs]=key;mval[hs]=v;}
int KMAX=9; char cachefile[256];
static void loadcache(){ FILE*f=fopen(cachefile,"r"); if(!f)return; unsigned long long k; int v; while(fscanf(f,"%llu %d",&k,&v)==2) mput(k,v); fclose(f);}
static void savecache(u64 k,int v){ FILE*f=fopen(cachefile,"a"); if(!f)return; fprintf(f,"%llu %d\n",(unsigned long long)k,v); fclose(f);}
double blkdeadline=0, WLIM=0; int blkabort=0; long ninexact=0;
int nfix=0; u32 fixm[64]; int fixe[64], fixs0=0;
// ---- search context ----
#define MAXK 40
typedef struct{ int N; int H[MAXK]; char rel[MAXK][MAXK]; short M[MAXK][MAXK]; u32 Fs[MAXK+1][MAXK]; int sumv,best; int cur[MAXK]; int bestc[MAXK]; int pf[64]; int rtot[64];
  int stride,rank; long nodes, iters; int found; int target; int usefix; } Ctx;
int LFt[MAXK+2]; // LF_r(Q_h): max induced linear forest with <= r paths (h=5: 14,14,15,16,16,...)
static int bound(Ctx*c,int from,u32*F){
  int N=c->N; int ub[MAXK]; for(int j=from;j<N;j++) ub[j]=ubF(F[j]);
  int dp[MAXK+1]; dp[from]=0;
  int cnt[64], su[64];
  for(int b=from;b<N;b++){ int s=0, bestv=1<<29, G=0;
    memset(cnt,0,sizeof cnt); memset(su,0,sizeof su);
    for(int a=b;a>=from;a--){ s+=ub[a]; int f=c->H[a];
      int old = cnt[f]? (su[f]<LFt[cnt[f]]?su[f]:LFt[cnt[f]]) : 0;
      cnt[f]++; su[f]+=ub[a]; int nw = su[f]<LFt[cnt[f]]?su[f]:LFt[cnt[f]];
      G += nw-old;
      int cost=s; if(G<cost)cost=G; if(c->M[a][b]>=0&&c->M[a][b]<cost)cost=c->M[a][b]; int v=dp[a]+cost; if(v<bestv)bestv=v;
    }
    dp[b+1]=bestv; }
  // global per-fibre bound: placed + future in fibre f <= LF[rtot_f]
  int G2=0; int done[64]={0};
  for(int j=from;j<N;j++){ int f=c->H[j]; if(done[f])continue; done[f]=1; int sf=0; for(int t=j;t<N;t++) if(c->H[t]==f) sf+=ub[t];
    int cap=LFt[c->rtot[f]]-c->pf[f]; G2 += sf<cap?sf:cap; }
  return dp[N]<G2?dp[N]:G2;
}
long NODELIM=0; int aborted=0; double wstart;
static void dfs(Ctx*c,int i,int s){
  c->nodes++; if(aborted||blkabort) return;
  if(blkdeadline>0 && (c->nodes&255)==0 && (double)clock()/CLOCKS_PER_SEC > blkdeadline){ blkabort=1; return; } if(NODELIM && c->usefix==2 && (c->nodes&255)==0 && (double)clock()/CLOCKS_PER_SEC - wstart > NODELIM){ aborted=1; return; }
  int N=c->N;
  if(i==N){ if(c->sumv>c->best){ c->best=c->sumv; memcpy(c->bestc,c->cur,sizeof c->cur); c->found=1; } return; }
  int rest = (i+1<N)? bound(c,i+1,c->Fs[i]) : 0;
  int need=c->best+1-c->sumv-rest; if(need<1)need=1;
  u32 F=c->Fs[i][i];
  P*L=pl[s]; int n=pn[s];
  for(int k=0;k<n;k++){ P*p=&L[k]; if(p->len<need)break; if(p->mask&F)continue;
    if(((++c->iters)&63)==0){ double now=(double)clock()/CLOCKS_PER_SEC;
      if(blkdeadline>0 && now>blkdeadline){ blkabort=1; return; }
      if(NODELIM && c->usefix==2 && now-wstart>NODELIM){ aborted=1; return; } }
    if(aborted||blkabort) return;
    if(c->usefix && i<nfix){ if(p->mask!=fixm[i]||p->end!=fixe[i]) continue; }
    else if(i==0){ if(k%c->stride!=c->rank) continue;
      int nxt=0,ok=1; for(int t=0;t<p->len-1;t++){ if(p->tr[t]>nxt){ok=0;break;} if(p->tr[t]==nxt)nxt++; } if(!ok)continue; }
    u32*FN=c->Fs[i+1]; u32 nb=0; int nbd=0;
    for(int j=i+1;j<N;j++){ u32 f=c->Fs[i][j]; int r=c->rel[i][j];
      if(r==2) f|= (j==i+1)? (p->mask&~(1u<<p->end)) : p->mask;
      else if(r==1){ if(!nbd){nb=nbhd(p->mask);nbd=1;} f|=nb; }
      FN[j]=f; }
    if(i+1<N && (FN[i+1]>>p->end&1)) continue;
    c->pf[c->H[i]]+=p->len; int r2 = (i+1<N)? bound(c,i+1,FN):0; c->pf[c->H[i]]-=p->len;
    if(c->sumv+p->len+r2<=c->best) continue;
    c->cur[i]=k; c->sumv+=p->len; c->pf[c->H[i]]+=p->len; dfs(c,i+1,p->end); c->sumv-=p->len; c->pf[c->H[i]]-=p->len;
    if(c->target && c->best>=c->target) return;
  }
}
static void fillM(Ctx*c){
  for(int a=0;a<c->N;a++)for(int b=a;b<c->N;b++){ c->M[a][b]=-1; if(a==b){c->M[a][b]=MAXP;continue;}
    if(a==0&&b==c->N-1) continue; if(b-a+1>KMAX) continue; c->M[a][b]=mget(canonkey(c->H+a,b-a+1)); }
}
static void setup(Ctx*c,const int*Hs,int k){
  memset(c,0,sizeof(Ctx)); c->N=k; memcpy(c->H,Hs,k*sizeof(int));
  for(int a=0;a<k;a++)for(int b=0;b<k;b++){ int d=__builtin_popcount(Hs[a]^Hs[b]); c->rel[a][b]= a==b?0 : d==0?1 : d==1?2 : 0; }
  fillM(c); c->stride=1; for(int a=0;a<k;a++) c->rtot[Hs[a]]++;
}
double T0;
static int blockmax(const int*Hs,int k);
static void ensure_sub(const int*Hs,int k){
  for(int len=2;len<k&&len<=KMAX;len++) for(int a=0;a+len<=k;a++){ u64 kk=canonkey(Hs+a,len); if(mget(kk)<0){ int v=blockmax(Hs+a,len); mput(kk,v); savecache(kk,v);} }
}
static int blockmax(const int*Hs,int k){ // exact max of window (k<=KMAX)
  if(k==1) return MAXP;
  u64 key=canonkey(Hs,k); int v=mget(key); if(v>=0) return v;
  ensure_sub(Hs,k);
  Ctx*c=malloc(sizeof(Ctx)); setup(c,Hs,k);
  u32 F0[MAXK]={0}; int ub0=bound(c,0,F0); int r=0;
  // windows are only ever used as UPPER bounds: on time-out at target t (t+1 already refuted), store t
  double savedl=blkdeadline; int savea=blkabort; blkdeadline = WLIM>0 ? (double)clock()/CLOCKS_PER_SEC + WLIM : 0; blkabort=0;
  for(int t=ub0;t>0;t--){ c->best=t-1; c->target=t; c->found=0; dfs(c,0,0);
    if(c->found){r=c->best;break;}
    if(blkabort){ r=t; ninexact++; FILE*f=fopen("logs/windows_inexact.txt","a"); if(f){ fprintf(f,"%llu %d k=%d\n",(unsigned long long)key,t,k); fclose(f);} break; } }
  blkdeadline=savedl; blkabort=savea;
  free(c); return r;
}
static void printsol(Ctx*c){
  printf("FOUND %d :",c->best); int s=0;
  for(int i=0;i<c->N;i++){ P*p=&pl[s][c->bestc[i]]; int v=s; printf(" %d",v|(c->H[i]<<h)); for(int k=0;k<p->len-1;k++){v^=1<<p->tr[k]; printf(" %d",v|(c->H[i]<<h));} s=p->end; }
  printf("\n"); fflush(stdout);
}
// decide word: returns 1 if >= V found
static int decide(const int*Hs,int k,int V,const char*tag){
  ensure_sub(Hs,k);
  Ctx*c=malloc(sizeof(Ctx)); setup(c,Hs,k);
  if(k<=KMAX){ int mm=mget(canonkey(Hs,k)); if(mm>=0 && mm<V){ printf("UNSAT %s V=%d cached_max=%d\n",tag,V,mm); free(c); return 0; } }
  u32 F0[MAXK]={0}; int ub0=bound(c,0,F0);
  if(ub0<V){ printf("UNSAT %s V=%d rootbound=%d\n",tag,V,ub0); fflush(stdout); free(c); return 0; }
  c->best=V-1; c->target=V; c->usefix=NODELIM?2:1; aborted=0; wstart=(double)clock()/CLOCKS_PER_SEC; dfs(c,0,fixs0);
  if(c->found) printsol(c);
  if(aborted && !c->found){ printf("TIMEOUT %s V=%d rootbound=%d nodes=%ld (time limit)\n",tag,V,ub0,c->nodes); fflush(stdout); aborted=0; free(c); return 0; }
  printf("%s %s V=%d rootbound=%d nodes=%ld t=%.1f\n",c->found?"SAT":"UNSAT",tag,V,ub0,c->nodes,(double)clock()/CLOCKS_PER_SEC-T0); fflush(stdout);
  int f=c->found; free(c); return f;
}
// ---- word enumeration ----
#define RS (1<<22)
char **rset; int rsetn=0;
static u64 strh(const char*w){u64 x=1469598103934665603ULL; while(*w){x^=(unsigned char)*w++; x*=1099511628211ULL;} return x;}
static int rhas(const char*w){ if(!rset) return 0; u64 i=strh(w)&(RS-1); while(rset[i]){ if(!strcmp(rset[i],w)) return 1; i=(i+1)&(RS-1);} return 0; }
static void radd(const char*w){ u64 i=strh(w)&(RS-1); while(rset[i]){ if(!strcmp(rset[i],w)) return; i=(i+1)&(RS-1);} rset[i]=strdup(w); rsetn++; }
static void loadresume(const char*fn){ FILE*f=fopen(fn,"r"); if(!f)return; if(!rset) rset=calloc(RS,sizeof(char*)); char line[512];
  while(fgets(line,512,f)){ char*p=strstr(line,"word="); if(!p)continue; p+=5; char w[64]; int n=0; while(p[n]&&p[n]!=' '&&p[n]!='\n'&&n<63){w[n]=p[n];n++;} w[n]=0; radd(w);} fclose(f); }
int L, V, shards=1, shard=0; long wcount=0, wsurv=0, wsat=0; int Hw[MAXK]; int wd[MAXK];
static int wordUB(int k){ // DP bound with windows over the first k segments; unknown windows bounded by sums of sub windows
  int dp[MAXK+1]; dp[0]=0;
  for(int b=0;b<k;b++){ int bestv=1<<29; for(int a=b;a>=0&&b-a+1<=KMAX;a--){ int mm=(a==b)?MAXP:mget(canonkey(Hw+a,b-a+1)); if(mm<0) mm=1<<20; int v=dp[a]+mm; if(v<bestv)bestv=v; } dp[b+1]=bestv; }
  return dp[k];
}
int Wk[MAXK]; // Wk[r]: max over all r-segment windows (upper bound for an unknown future of r segments)
static void enumw(int k,int nl){ // k = segments placed (word letters = k-1)
  if(k>=2){ // ensure windows ending at k-1 cached
    for(int a=k-2;a>=0&&k-a<=KMAX;a--){ u64 kk=canonkey(Hw+a,k-a); if(mget(kk)<0){int v=blockmax(Hw+a,k-a); mput(kk,v); savecache(kk,v);} }
  }
  int r=L+1-k; // remaining segments
  int ub=wordUB(k);
  // future bound: min partition of r into window sizes using Wk
  int fb[MAXK+1]; fb[0]=0; for(int q=1;q<=r;q++){ fb[q]=1<<29; for(int s=1;s<=q&&s<=KMAX;s++){ int v=fb[q-s]+Wk[s]; if(v<fb[q])fb[q]=v; } }
  if(ub+fb[r]<V) return;
  if(k==L+1){
    // reversal canonical check
    int rv[MAXK]; for(int t=0;t<L;t++) rv[t]=wd[L-1-t]; int lab[8];for(int i=0;i<8;i++)lab[i]=-1; int n2=0; int cmp=0;
    for(int t=0;t<L;t++){ if(lab[rv[t]]<0)lab[rv[t]]=n2++; int x=lab[rv[t]]; if(cmp==0){ if(x<wd[t])cmp=-1; else if(x>wd[t])cmp=1; } }
    if(cmp<0) return;
    wcount++; if(wcount%shards!=shard) return;
    wsurv++;
    char tag[128]; char ws[MAXK+1]; for(int t=0;t<L;t++)ws[t]='0'+wd[t]; ws[L]=0;
    if(rhas(ws)) return; sprintf(tag,"word=%s ub=%d",ws,ub);
    if(getenv("SKIPHAM")){ int seen[64]={0},d=0; for(int t=0;t<=L;t++){ if(!seen[Hw[t]])d++; seen[Hw[t]]=1; } if(d==L+1 && d==(1<<m)){ printf("HAM %s\n",tag); fflush(stdout); return; } }
    if(getenv("COUNTONLY")){ if(getenv("PRINTW")) printf("SURV %s\n",tag); }
    else if(decide(Hw,L+1,V,tag)) wsat++;
    return;
  }
  for(int a=0;a<m && a<=nl;a++){ wd[k-1]=a; Hw[k]=Hw[k-1]^(1<<a); enumw(k+1, a==nl?nl+1:nl); }
}

int liptest_main(){ // compare lip() with brute force over enumerated paths on random forbidden sets
  srand(12345); long bad=0;
  for(int it=0;it<200000;it++){ u32 F=0; int nf=rand()%28; for(int t=0;t<nf;t++) F|=1u<<(rand()%32);
    u32 A=~F; int br=0; for(int s=0;s<32;s++) for(int k=0;k<pn[s];k++) if(!(pl[s][k].mask&F)){ if(pl[s][k].len>br)br=pl[s][k].len; break; }
    if(lip(A)!=br){bad++; if(bad<5)printf("mismatch F=%x lip=%d brute=%d\n",F,lip(A),br);} }
  printf("liptest bad=%ld\n",bad); return 0; }
int main(int argc,char**argv){
  if(getenv("KMAX"))KMAX=atoi(getenv("KMAX")); sprintf(cachefile,"blocks_h%s.txt",argv[1]); if(getenv("CACHE"))strcpy(cachefile,getenv("CACHE"));
  h=atoi(argv[1]);m=atoi(argv[2]);V=atoi(argv[3]);
  QMASK=(h==5)?0xffffffffu:((1u<<(1<<h))-1);
  for(int k=0;k<h;k++){AXM[k]=0;for(int u=0;u<(1<<h);u++)if(!(u>>k&1))AXM[k]|=1u<<u;}
  for(int v=0;v<(1<<h);v++){NB[v]=0;for(int i=0;i<h;i++)NB[v]|=1u<<(v^(1<<i));}
  for(int s=0;s<(1<<h);s++){gen(s,s,1u<<s,0,1); qsort(pl[s],pn[s],sizeof(P),cmpP);}
  ck=calloc(1u<<CB,4); cv=calloc(1u<<CB,1); mkey=calloc(1u<<MC,8); mval=calloc(1u<<MC,2);
  if(getenv("WLIM")) WLIM=atof(getenv("WLIM"));
  if(getenv("NODELIM")) NODELIM=atol(getenv("NODELIM"));
  if(getenv("FIX")){ char*q=getenv("FIX"); fixs0=strtol(q,&q,10); while(*q==','){ q++; fixm[nfix]=strtoul(q,&q,10); q++; fixe[nfix]=strtol(q,&q,10); nfix++; } }
  if(getenv("LIPTEST")) return liptest_main();
  for(int r=0;r<=MAXK+1;r++) LFt[r]= r*MAXP;
  if(h==5 && !getenv("NOLF")){ int t5[]={0,14,14,15,16}; for(int r=0;r<=MAXK+1;r++) LFt[r]= r<5? t5[r] : 16; }
  loadcache(); T0=(double)clock()/CLOCKS_PER_SEC;
  if(!strcmp(argv[4],"-w")){ // precompute all canonical windows with r segments, sharded
    int r=atoi(argv[5]); int sh=atoi(argv[6]), sd=atoi(argv[7]); int wl[MAXK]; int Hs[MAXK]; long tot=1, cnt=0; for(int t=0;t<r-1;t++)tot*=m;
    for(long code=0;code<tot;code++){ long cc=code; int nl=0,ok=1; Hs[0]=0;
      for(int t=0;t<r-1;t++){ wl[t]=cc%m; cc/=m; if(wl[t]>nl){ok=0;break;} if(wl[t]==nl)nl++; Hs[t+1]=Hs[t]^(1<<wl[t]); }
      if(!ok)continue; u64 kk=canonkey(Hs,r); if(kk!=canonkey(Hs,r))continue; cnt++; if(cnt%sh!=sd)continue;
      loadcache(); if(mget(kk)>=0)continue; int v=blockmax(Hs,r); mput(kk,v); savecache(kk,v);
      fprintf(stderr,"r=%d word#%ld max=%d t=%.0f\n",r,cnt,v,(double)clock()/CLOCKS_PER_SEC-T0); }
    printf("WDONE r=%d shard=%d/%d\n",r,sd,sh); return 0; }
  if(strcmp(argv[4],"-e")){
    char*w=argv[4]; int k=strlen(w)+1; int Hs[MAXK]; Hs[0]=0; for(int t=0;t<k-1;t++) Hs[t+1]=Hs[t]^(1<<(w[t]-'0'));
    char tag[128]; sprintf(tag,"word=%s",w); decide(Hs,k,V,tag);
  } else {
    L=atoi(argv[5]); if(argc>7){shards=atoi(argv[6]);shard=atoi(argv[7]);}
    if(getenv("RESUME")) { loadresume(getenv("RESUME")); fprintf(stderr,"resume: %d words skipped\n",rsetn); }
    // Wk: max over all windows of r segments = max over canonical words of length r-1 (computed lazily by enumeration)
    Wk[0]=0; Wk[1]=MAXP;
    for(int r=2;r<=KMAX;r++){ // enumerate all canonical words of r-1 letters
      int best=0; int wl[MAXK]; int Hs[MAXK]; long tot=1; for(int t=0;t<r-1;t++)tot*=m;
      for(long code=0;code<tot;code++){ long c=code; int nl=0,ok=1; Hs[0]=0;
        for(int t=0;t<r-1;t++){ wl[t]=c%m; c/=m; if(wl[t]>nl){ok=0;break;} if(wl[t]==nl)nl++; Hs[t+1]=Hs[t]^(1<<wl[t]); }
        if(!ok)continue; u64 kk=canonkey(Hs,r); int v=mget(kk); if(v<0){ v=blockmax(Hs,r); mput(kk,v); savecache(kk,v);} if(v>best)best=v; }
      Wk[r]=best; fprintf(stderr,"W[%d]=%d (%.0fs)\n",r,best,(double)clock()/CLOCKS_PER_SEC-T0);
    }
    Hw[0]=0; enumw(1,0);
    printf("ENUMDONE L=%d V=%d shard=%d/%d words=%ld decided=%ld sat=%ld t=%.0f\n",L,V,shard,shards,wcount,wsurv,wsat,(double)clock()/CLOCKS_PER_SEC-T0);
  }
}
