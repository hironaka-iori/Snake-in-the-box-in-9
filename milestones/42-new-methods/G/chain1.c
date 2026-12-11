// chain1: exact single-segment fibre-chain search in Q_h x Q_m.
// Fibre order = Hamiltonian path H of Q_m. Segments P_0..P_{N-1} are induced paths of Q_h,
// end(P_i)=start(P_{i+1}), P_i & P_{i+1} = {that point}, P_i & P_j = 0 if H_i ~ H_j, |i-j|>1.
// Decides whether total vertices >= V is reachable (branch and bound, maximising).
// usage: chain1 h m V hamfile hamidx [stride rank] [maxfound]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint32_t u32;
int h,m,N,V,H[64]; int adjF[64][64];
// paths per start vertex sorted by length desc
typedef struct{u32 mask; unsigned char end,len; unsigned char tr[16];} P;
P *pl[32]; int pn[32], pcap[32];
int lenstart[32][40]; // index of first path with len < L... (pos where len<=L-1 starts)
u32 NB[32];
// global undirected list for ub, by len desc
u32 *ul; unsigned char *ulen; int un, ucap;
static void addp(int s,u32 mask,int e,int len,unsigned char*tr){
  if(pn[s]==pcap[s]){pcap[s]=pcap[s]?pcap[s]*2:1024;pl[s]=realloc(pl[s],pcap[s]*sizeof(P));}
  P*p=&pl[s][pn[s]++];p->mask=mask;p->end=e;p->len=len;memcpy(p->tr,tr,16);
  if(s<=e){ if(un==ucap){ucap=ucap?ucap*2:1024;ul=realloc(ul,ucap*4);ulen=realloc(ulen,ucap);} ul[un]=mask;ulen[un]=len;un++;}
}
unsigned char trbuf[16];
static void gen(int s,int v,u32 used,u32 blk,int len){
  addp(s,used,v,len,trbuf);
  for(int i=0;i<h;i++){int w=v^(1<<i); if((blk|used)>>w&1)continue; trbuf[len-1]=i;
    gen(s,w,used|1u<<w,blk|NB[v]|1u<<v,len+1); trbuf[len-1]=0;}
}
static int cmpP(const void*a,const void*b){return ((P*)b)->len-((P*)a)->len;}
// sort ul by len desc
static void sortu(){ int *idx=malloc(un*sizeof(int)); int c[40]={0}; for(int i=0;i<un;i++)c[ulen[i]]++;
  int pos[40];int t=0;for(int L=39;L>=0;L--){pos[L]=t;t+=c[L];}
  u32*nm=malloc(un*4);unsigned char*nl=malloc(un);for(int i=0;i<un;i++){int q=pos[ulen[i]]++;nm[q]=ul[i];nl[q]=ulen[i];}
  free(ul);free(ulen);ul=nm;ulen=nl;free(idx);}
// cache for maxpath avoiding F
#define CB 22
u32 *ck; unsigned char *cv;
static int ubF(u32 F){
  uint64_t hsh=(F*0x9E3779B97F4A7C15ULL)>>(64-CB); 
  while(cv[hsh]){ if(ck[hsh]==F) return cv[hsh]-1; hsh=(hsh+1)&((1u<<CB)-1);}  
  int r=0; for(int i=0;i<un;i++) if(!(ul[i]&F)){r=ulen[i];break;}
  ck[hsh]=F;cv[hsh]=r+1; return r;
}
long nodes=0; int best=0; int curP[64]; int bestP[64]; int stride=1,rank=0; int maxfound=1, nfound=0;
u32 Fs[65][64]; // Fs[i][j]: forbidden for fibre-position j given P_0..P_{i-1}
int sumv=0;
static void report(){
  // build Q_{h+m} vertex sequence and print
  printf("FOUND %d :",sumv); 
  for(int i=0;i<N;i++){P*p=&pl[i==0?0:pl[0][0].end*0+0][0]; (void)p;}
  // reconstruct: for each segment from start s with transitions
  int s=0; // start of P_0 is 0
  for(int i=0;i<N;i++){ P*p=&pl[s][curP[i]]; int v=s; printf(" %d",v|(H[i]<<h)); for(int k=0;k<p->len-1;k++){v^=1<<p->tr[k]; printf(" %d",v|(H[i]<<h));} s=p->end; }
  printf("\n"); fflush(stdout);
}
static void dfs(int i,int s){ // place P_i starting at s
  nodes++;
  if(i==N){ if(sumv>=V){report(); nfound++; if(nfound>=maxfound) exit(0);} return; }
  // bound for positions > i
  int rest=0; for(int j=i+1;j<N;j++) rest+=ubF(Fs[i][j]);
  int need=V-sumv-rest; if(need<1)need=1;
  u32 F=Fs[i][i];
  P*L=pl[s]; int n=pn[s];
  for(int k=0;k<n;k++){ P*p=&L[k]; if(p->len<need)break; if(p->mask&F)continue;
    if(i==0){ // canonical first-use, start 0
      if(k%stride!=rank) continue;
      int nxt=0,ok=1; for(int t=0;t<p->len-1;t++){ if(p->tr[t]>nxt){ok=0;break;} if(p->tr[t]==nxt)nxt++; } if(!ok)continue; }
    // update forbids
    int r2=0; u32*FN=Fs[i+1]; 
    for(int j=i+1;j<N;j++){ u32 f=Fs[i][j]; if(adjF[H[i]][H[j]]) f|= (j==i+1)? (p->mask&~(1u<<p->end)) : p->mask; FN[j]=f; }
    for(int j=i+2;j<N;j++) r2+=ubF(FN[j]);
    if(i+1<N){ // next starts at end: end must not be in FN[i+1]
      if(FN[i+1]>>p->end&1) continue;
      r2+=ubF(FN[i+1]);
    }
    if(sumv+p->len+r2<V) continue;
    curP[i]=k; sumv+=p->len; dfs(i+1,p->end); sumv-=p->len;
  }
}
int main(int argc,char**argv){
  h=atoi(argv[1]);m=atoi(argv[2]);V=atoi(argv[3]); N=1<<m;
  FILE*f=fopen(argv[4],"r"); int idx=atoi(argv[5]); if(argc>7){stride=atoi(argv[6]);rank=atoi(argv[7]);} if(argc>8)maxfound=atoi(argv[8]);
  char line[1024]; for(int l=0;l<=idx;l++) if(!fgets(line,1024,f)){fprintf(stderr,"no line\n");return 1;}
  char*q=line; for(int i=0;i<N;i++) H[i]=strtol(q,&q,10);
  for(int a=0;a<N;a++)for(int b=0;b<N;b++)adjF[a][b]=__builtin_popcount(a^b)==1;
  for(int v=0;v<(1<<h);v++){NB[v]=0;for(int i=0;i<h;i++)NB[v]|=1u<<(v^(1<<i));}
  for(int s=0;s<(1<<h);s++){gen(s,s,1u<<s,0,1); qsort(pl[s],pn[s],sizeof(P),cmpP);}
  sortu(); ck=calloc(1u<<CB,4); cv=calloc(1u<<CB,1);
  memset(Fs,0,sizeof Fs);
  dfs(0,0);
  printf("DONE h=%d m=%d V=%d ham=%d rank=%d/%d nodes=%ld found=%d\n",h,m,V,idx,rank,stride,nodes,nfound);
}
