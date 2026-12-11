// for sample canonical A of length LA, count induced paths (labelled, directed) in Q6\A by vertex count
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
static u64 nb[64]; static long long cnt[70];
static void dfsB(int v,u64 bl,int len){ cnt[len]++;
  for(int b=0;b<6;b++){int w=v^(1<<b); if((bl>>w)&1) continue; dfsB(w, bl|nb[v]|(1ULL<<w), len+1);} }
static int LA, done=0, want; 
static void dfsA(int v,u64 path,u64 bl,int len,int maxbit){
  if(done>=want) return;
  if(len==LA){ done++; for(int i=0;i<70;i++)cnt[i]=0;
    for(int s=0;s<64;s++) if(!((path>>s)&1)) dfsB(s,path|(1ULL<<s),1);
    long long c18=0,c20=0,c22=0,c24=0; for(int i=18;i<70;i++){c18+=cnt[i]; if(i>=20)c20+=cnt[i]; if(i>=22)c22+=cnt[i]; if(i>=24)c24+=cnt[i];}
    printf("A#%d >=18:%lld >=20:%lld >=22:%lld >=24:%lld\n",done,c18,c20,c22,c24); return; }
  for(int b=0;b<6 && b<=maxbit+1;b++){int w=v^(1<<b); if((bl>>w)&1) continue;
    dfsA(w,path|(1ULL<<w), bl|nb[v]|(1ULL<<w), len+1, b>maxbit?b:maxbit);}
}
int main(int argc,char**argv){LA=atoi(argv[1]); want=atoi(argv[2]);
 for(int v=0;v<64;v++){nb[v]=0;for(int b=0;b<6;b++)nb[v]|=1ULL<<(v^(1<<b));}
 dfsA(0,1,1,1,-1);}
