// M2: for each canonical Q6 induced path A (from 0, canonical bit order, >= LA vertices),
// find max |B| for an induced path B in Q6 with B∩A ⊆ {} (mode 0) or B∩A = {end of A}=start of B (mode 1).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
static u64 nb[64];
static int best; static u64 allowed;
static void dfsB(int v,u64 bl,int len){
  if(len>best) best=len;
  if(best>=27) return;
  for(int b=0;b<6;b++){int w=v^(1<<b); if((bl>>w)&1) continue;
    dfsB(w, bl|nb[v]|(1ULL<<w), len+1);}
}
static int maxB_free(u64 A){ // B disjoint from A
  best=0; u64 forb=A;
  for(int s=0;s<64;s++) if(!((forb>>s)&1)) dfsB(s, forb|(1ULL<<s),1);
  return best;}
static int maxB_from(u64 A,int s){ best=0; dfsB(s, A|(1ULL<<s), 1); return best;}
static int LA, mode; static long long hist[30][30]; static int gmax=0; static long long nA=0;
static void dfsA(int v,u64 path,u64 bl,int len,int maxbit){
  if(len>=LA){ nA++; int mb = mode==0? maxB_free(path) : maxB_from(path & ~(1ULL<<v) ,v);
     hist[len][mb]++; if(len+mb>gmax){gmax=len+mb; fprintf(stderr,"new max %d (A=%d B=%d) A=%016llx\n",gmax,len,mb,(unsigned long long)path);} }
  for(int b=0;b<6 && b<=maxbit+1;b++){int w=v^(1<<b); if((bl>>w)&1) continue;
    dfsA(w,path|(1ULL<<w), bl|nb[v]|(1ULL<<w), len+1, b>maxbit?b:maxbit);}
}
int main(int argc,char**argv){LA=atoi(argv[1]);mode=atoi(argv[2]);
 for(int v=0;v<64;v++){nb[v]=0;for(int b=0;b<6;b++)nb[v]|=1ULL<<(v^(1<<b));}
 dfsA(0,1,1,1,-1);
 printf("mode %d LA>=%d nA=%lld gmax=%d\n",mode,LA,nA,gmax);
 for(int a=LA;a<=27;a++){printf("A=%d:",a);for(int b=0;b<=27;b++) if(hist[a][b]) printf(" %d:%lld",b,hist[a][b]); printf("\n");}
}
