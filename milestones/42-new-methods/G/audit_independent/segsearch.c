/* Independent audit: longest induced path in Q5 x Q_D with at most K light-axis edges.
 * Decision version: does an induced path with >= T vertices exist?
 * Segment-level DFS: each segment is an induced path inside one Q5 fibre.
 * Pruning bound: placed + |current segment| + growth bound + Wt[K-i], where Wt[j] is an
 * already-proven upper bound for an induced path with <= j-1 light edges (j segments).
 * Wt[0]=0.  Symmetry: start vertex = (0,0); heavy axes in first-use order; light axes in
 * first-use order.  Both are automorphisms preserving the heavy/light split.
 * usage: segsearch D K T Wt1 Wt2 ... WtK
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int D, K, T;
static int Wt[128];
static unsigned N5[32];
static unsigned blocked[64];
static long long nodes;
static int found;
static int segFib[128], segLen[128], segV[128][32];
static int curV[128][40];

static unsigned closedN(unsigned m){ unsigned r=0; while(m){int v=__builtin_ctz(m); m&=m-1; r|=N5[v];} return r; }
static void commit(int f, unsigned m){
  blocked[f] |= closedN(m);
  for(int a=0;a<D;a++) blocked[f^(1<<a)] |= m;
}

static void seg(int i,int g,int s,int prevFib,unsigned prevHeavy,int placed,int uH,int uL);

static void dfsP(int i,int g,unsigned forb,int len,int last,unsigned Pm,unsigned NP,int placed,int uH,int uL){
  if(found) return;
  nodes++;
  int total = placed+len;
  if(total >= T){
    found=1; segFib[i]=g; segLen[i]=len; memcpy(segV[i],curV[i],sizeof(int)*len);
    printf("FOUND segments=%d total=%d\n", i+1, total);
    for(int j=0;j<=i;j++){ printf("seg %d fibre %d len %d :", j, segFib[j], segLen[j]);
      for(int t=0;t<segLen[j];t++) printf(" %d", segV[j][t]); printf("\n"); }
    printf("VERTS");
    for(int j=0;j<=i;j++) for(int t=0;t<segLen[j];t++) printf(" %d", segV[j][t] | (segFib[j]<<5));
    printf("\n");
    return;
  }
  /* cross to next segment */
  if(i < K && total + Wt[K-i] >= T){
    segFib[i]=g; segLen[i]=len; memcpy(segV[i],curV[i],sizeof(int)*len);
    int amax = uL < D-1 ? uL : D-1;
    for(int a=0;a<=amax && !found;a++){
      int nuL = (a==uL)? uL+1 : uL;
      seg(i+1, g^(1<<a), last, g, Pm, total, uH, nuL);
    }
  }
  /* extend current segment */
  unsigned bad = forb|Pm|NP;
  unsigned freeM = ~bad & ~N5[last]; /* vertices still available besides neighbours of last: coarse */
  int growth = 14-len; int fc = __builtin_popcount(~bad) ; if(fc<growth) growth=fc;
  (void)freeM;
  if(i < K){ if(placed+len+growth+Wt[K-i] < T) return; }
  else { if(placed+len+growth < T) return; }
  int bmax = uH < 4 ? uH : 4;
  for(int b=0;b<=bmax && !found;b++){
    int v = last^(1<<b);
    if((bad>>v)&1) continue;
    curV[i][len]=v;
    dfsP(i,g,forb,len+1,v,Pm|(1u<<v),NP|N5[last],placed,(b==uH)?uH+1:uH,uL);
  }
}

static void seg(int i,int g,int s,int prevFib,unsigned prevHeavy,int placed,int uH,int uL){
  unsigned forb = blocked[g];
  if(i>0){ if((forb>>s)&1) return; forb |= prevHeavy & ~(1u<<s); }
  unsigned saved[64]; memcpy(saved,blocked,sizeof(unsigned)*(1<<D));
  if(i>0) commit(prevFib,prevHeavy);
  if(!((forb>>s)&1)){
    curV[i][0]=s;
    dfsP(i,g,forb,1,s,1u<<s,0,placed,uH,uL);
  }
  memcpy(blocked,saved,sizeof(unsigned)*(1<<D));
}

int main(int argc,char**argv){
  if(argc<4){fprintf(stderr,"usage\n");return 1;}
  D=atoi(argv[1]); K=atoi(argv[2]); T=atoi(argv[3]);
  Wt[0]=0;
  for(int j=1;j<=K;j++){ Wt[j] = (argc>3+j)? atoi(argv[3+j]) : 14*j; }
  for(int v=0;v<32;v++){ N5[v]=1u<<v; for(int b=0;b<5;b++) N5[v]|=1u<<(v^(1<<b)); }
  memset(blocked,0,sizeof blocked);
  setvbuf(stdout,NULL,_IONBF,0);
  printf("D=%d K=%d T=%d Wt:",D,K,T); for(int j=0;j<=K;j++) printf(" %d",Wt[j]); printf("\n");
  seg(0,0,0,0,0,0,0,0);
  printf("RESULT %s nodes=%lld\n", found?"FOUND":"NONE", nodes);
  return 0;
}
