// chain2: exact single-segment fibre-chain search in Q_h x Q_m with block bounds.
// Fibre order = Hamiltonian path H of Q_m (positions 0..N-1). Segment P_i: induced path of Q_h in fibre H[i].
// end(P_i)=start(P_{i+1}), P_i & P_{i+1} = {that point}, P_i & P_j = {} if H[i]~H[j] and |i-j|>1.
// Bound: DP over partitions of the unplaced positions into consecutive blocks, each block costing
// min(exact block max M (computed recursively, cached by canonical light word), sum of per-fibre ub).
// usage: chain2 h m V hamfile hamidx [stride rank]   -> decides whether total vertices >= V exists.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
typedef uint32_t u32; typedef uint64_t u64;
int h, m;
typedef struct{u32 mask; unsigned char end,len; unsigned char tr[16];} P;
P *pl[32]; int pn[32], pcap[32]; u32 NB[32];
u32 *ul; unsigned char *ulen; int un, ucap; int MAXP;
static void addp(int s,u32 mask,int e,int len,unsigned char*tr){
  if(pn[s]==pcap[s]){pcap[s]=pcap[s]?pcap[s]*2:1024;pl[s]=realloc(pl[s],pcap[s]*sizeof(P));}
  P*p=&pl[s][pn[s]++];p->mask=mask;p->end=e;p->len=len;memcpy(p->tr,tr,16);
  if(s<=e){ if(un==ucap){ucap=ucap?ucap*2:1024;ul=realloc(ul,ucap*4);ulen=realloc(ulen,ucap);} ul[un]=mask;ulen[un]=len;un++;}
  if(len>MAXP)MAXP=len;
}
unsigned char trbuf[16];
static void gen(int s,int v,u32 used,u32 blk,int len){
  addp(s,used,v,len,trbuf);
  for(int i=0;i<h;i++){int w=v^(1<<i); if((blk|used)>>w&1)continue; trbuf[len-1]=i;
    gen(s,w,used|1u<<w,blk|NB[v]|1u<<v,len+1); trbuf[len-1]=0;}
}
static int cmpP(const void*a,const void*b){return ((P*)b)->len-((P*)a)->len;}
static void sortu(){ int c[40]={0}; for(int i=0;i<un;i++)c[ulen[i]]++;
  int pos[40];int t=0;for(int L=39;L>=0;L--){pos[L]=t;t+=c[L];}
  u32*nm=malloc(un*4);unsigned char*nl=malloc(un);for(int i=0;i<un;i++){int q=pos[ulen[i]]++;nm[q]=ul[i];nl[q]=ulen[i];}
  free(ul);free(ulen);ul=nm;ulen=nl;}
u32 QMASK; int lipbest;
static void lipdfs(int v,u32 used,u32 blk,int len,u32 A){
  if(len>lipbest)lipbest=len; if(lipbest>=MAXP) return;
  u32 avail=A&~blk&~used; if(len+__builtin_popcount(avail)<=lipbest) return;
  for(int i=0;i<h;i++){int w=v^(1<<i); if(!(avail>>w&1))continue; lipdfs(w,used|1u<<w,blk|NB[v]|1u<<v,len+1,A); if(lipbest>=MAXP)return;}
}
static int lip(u32 A){ lipbest=0; u32 r=A; while(r){int v=__builtin_ctz(r); r&=r-1; lipdfs(v,1u<<v,0,1,A); if(lipbest>=MAXP)break;} return lipbest; }
#define CB 24
u32 *ck; unsigned char *cv;
static int ubF(u32 F){
  if(!F) return MAXP;
  u64 hs=((u64)F*0x9E3779B97F4A7C15ULL)>>(64-CB);
  while(cv[hs]){ if(ck[hs]==F) return cv[hs]-1; hs=(hs+1)&((1u<<CB)-1);}
  int r=lip(~F & QMASK);
  ck[hs]=F;cv[hs]=r+1; return r;
}
// ---- block max cache keyed by canonical word ----
#define MC 16
u64 mkey[1<<MC]; short mval[1<<MC];
static u64 canonkey(const int*Hs,int k){ // word letters -> first-use relabel, min over reversal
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
// ---- search context ----
typedef struct{ int N; int H[64]; char adj[64][64]; short M[64][64]; u32 Fs[65][64]; int sumv,best; int cur[64]; int bestc[64];
  int stride,rank; long nodes; int found; int target; } Ctx;
static int bound(Ctx*c,int from,u32*F,int skipstart){ // DP over positions from..N-1
  int N=c->N; int ub[64]; for(int j=from;j<N;j++) ub[j]=ubF(F[j]);
  int dp[65]; dp[from]=0;
  for(int b=from;b<N;b++){ int s=0, bestv=1<<29; 
    for(int a=b;a>=from;a--){ s+=ub[a]; int cost=s; if(c->M[a][b]>=0&&c->M[a][b]<cost)cost=c->M[a][b]; int v=dp[a]+cost; if(v<bestv)bestv=v; }
    dp[b+1]=bestv; }
  (void)skipstart; return dp[N];
}
static void dfs(Ctx*c,int i,int s){
  c->nodes++;
  int N=c->N;
  if(i==N){ if(c->sumv>c->best){ c->best=c->sumv; memcpy(c->bestc,c->cur,sizeof c->cur); c->found=1; } return; }
  int rest = (i+1<N)? bound(c,i+1,c->Fs[i],0) : 0;
  int need=c->best+1-c->sumv-rest; if(need<1)need=1;
  u32 F=c->Fs[i][i];
  P*L=pl[s]; int n=pn[s];
  for(int k=0;k<n;k++){ P*p=&L[k]; if(p->len<need)break; if(p->mask&F)continue;
    if(i==0){ if(k%c->stride!=c->rank) continue;
      int nxt=0,ok=1; for(int t=0;t<p->len-1;t++){ if(p->tr[t]>nxt){ok=0;break;} if(p->tr[t]==nxt)nxt++; } if(!ok)continue; }
    u32*FN=c->Fs[i+1];
    for(int j=i+1;j<N;j++){ u32 f=c->Fs[i][j]; if(c->adj[i][j]) f|= (j==i+1)? (p->mask&~(1u<<p->end)) : p->mask; FN[j]=f; }
    if(i+1<N && (FN[i+1]>>p->end&1)) continue;
    int r2 = (i+1<N)? bound(c,i+1,FN,0):0;
    if(c->sumv+p->len+r2<=c->best) continue;
    c->cur[i]=k; c->sumv+=p->len; dfs(c,i+1,p->end); c->sumv-=p->len;
    if(c->target && c->best>=c->target) return;
  }
}
// compute exact max for a fibre sequence (positions), using cached sub-block maxima
static int blockmax(const int*Hs,int k,int lb,int target,int stride,int rank,Ctx*out);
static void fillM(Ctx*c){
  for(int a=0;a<c->N;a++)for(int b=a;b<c->N;b++){ c->M[a][b]=-1; if(a==b){c->M[a][b]=MAXP;continue;}
    if(a==0&&b==c->N-1) continue; int v=mget(canonkey(c->H+a,b-a+1)); c->M[a][b]=v; }
}
static int blockmax(const int*Hs,int k,int lb,int target,int stride,int rank,Ctx*out){
  // ensure all proper sub-blocks cached (only when computing a full block exactly)
  if(k==1) return MAXP;
  u64 key=canonkey(Hs,k); if(!target && stride==1){int v=mget(key); if(v>=0) return v;}
  for(int len=2;len<k&&len<=KMAX;len++) for(int a=0;a+len<=k;a++){ u64 kk=canonkey(Hs+a,len); if(mget(kk)<0){ int v=blockmax(Hs+a,len,0,0,1,0,NULL); mput(kk,v);} }
  Ctx*c=calloc(1,sizeof(Ctx)); c->N=k; memcpy(c->H,Hs,k*sizeof(int));
  for(int a=0;a<k;a++)for(int b=0;b<k;b++)c->adj[a][b]=(abs(a-b)>=1)&&__builtin_popcount(Hs[a]^Hs[b])==1;
  fillM(c); c->stride=stride; c->rank=rank;
  int r;
  if(target){ c->best=lb; c->target=target; dfs(c,0,0); r=c->best; }
  else { u32 F0[64]={0}; int ub0=bound(c,0,F0,0); long nn=0;
    for(int t=ub0;;t--){ c->best=t-1; c->target=t; c->found=0; c->nodes=0; dfs(c,0,0); nn+=c->nodes; if(c->found){r=c->best;break;} if(t<=lb){r=lb;break;} }
    c->nodes=nn; } if(out) memcpy(out,c,sizeof(Ctx)); 
  if(!target && stride==1) mput(key,r);
  free(c); return r;
}
int main(int argc,char**argv){
  if(getenv("KMAX"))KMAX=atoi(getenv("KMAX")); sprintf(cachefile,"blocks_h%s.txt",argv[1]);
  h=atoi(argv[1]);m=atoi(argv[2]);int V=atoi(argv[3]); int N=1<<m;
  FILE*f=fopen(argv[4],"r"); int idx=atoi(argv[5]); int stride=1,rank=0; if(argc>7){stride=atoi(argv[6]);rank=atoi(argv[7]);}
  char line[1024]; for(int l=0;l<=idx;l++) if(!fgets(line,1024,f)){fprintf(stderr,"no line\n");return 1;}
  int H[64]; char*q=line; for(int i=0;i<N;i++) H[i]=strtol(q,&q,10);
  for(int v=0;v<(1<<h);v++){NB[v]=0;for(int i=0;i<h;i++)NB[v]|=1u<<(v^(1<<i));}
  for(int s=0;s<(1<<h);s++){gen(s,s,1u<<s,0,1); qsort(pl[s],pn[s],sizeof(P),cmpP);}
  QMASK=(h==5)?0xffffffffu:((1u<<(1<<h))-1); sortu(); ck=calloc(1u<<CB,4); cv=calloc(1u<<CB,1);
  clock_t t0=clock();
  // sub-blocks
  loadcache();
  for(int len=2;len<N&&len<=KMAX;len++) for(int a=0;a+len<=N;a++){ u64 kk=canonkey(H+a,len); if(mget(kk)<0){ int v=blockmax(H+a,len,0,0,1,0,NULL); mput(kk,v); savecache(kk,v);
       fprintf(stderr,"block len %d at %d: max %d  (%.1fs)\n",len,a,v,(double)(clock()-t0)/CLOCKS_PER_SEC);} }
  Ctx*c=malloc(sizeof(Ctx)); int r=blockmax(H,N,V-1,V,stride,rank,c);
  int sumv=0;
  if(c->found){ printf("FOUND %d :",r); int s=0; for(int i=0;i<N;i++){ P*p=&pl[s][c->bestc[i]]; int v=s; printf(" %d",v|(H[i]<<h)); for(int k=0;k<p->len-1;k++){v^=1<<p->tr[k]; printf(" %d",v|(H[i]<<h));} s=p->end; sumv+=p->len;} printf("\n"); }
  printf("%s h=%d m=%d V=%d ham=%d rank=%d/%d nodes=%ld best=%d time=%.1fs\n", c->found?"SAT":"UNSAT", h,m,V,idx,rank,stride,c->nodes,r,(double)(clock()-t0)/CLOCKS_PER_SEC);
}
