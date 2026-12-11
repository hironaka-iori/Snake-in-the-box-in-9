// count induced paths in Q6 from vertex 0 with canonical bit introduction order, by vertex count
#include <stdio.h>
#include <stdint.h>
typedef uint64_t u64;
static u64 nb[64]; static long long cnt[70];
static void dfs(int v,u64 path,u64 bl,int len,int maxbit){
  cnt[len]++;
  for(int b=0;b<6 && b<=maxbit+1;b++){int w=v^(1<<b); if((bl>>w)&1) continue;
    // w must not be adjacent to path except v: bl holds path|N(path minus v)
    dfs(w,path|(1ULL<<w), bl|nb[v]|(1ULL<<w) ,len+1, b>maxbit?b:maxbit);}
}
int main(){for(int v=0;v<64;v++){nb[v]=0;for(int b=0;b<6;b++)nb[v]|=1ULL<<(v^(1<<b));}
 // bl = vertices forbidden for next step: path vertices and neighbours of path vertices except current
 dfs(0,1,1,1,-1);
 for(int i=1;i<=28;i++) printf("%d %lld\n",i,cnt[i]);}
