#include <stdlib.h>
// count induced paths in Qn by vertex count, from start 0
#include <stdio.h>
#include <stdint.h>
int n; long cnt[64]; 
uint64_t nb(int v){uint64_t m=0;for(int i=0;i<n;i++)m|=1ULL<<(v^(1<<i));return m;}
uint64_t NB[64];
void dfs(int v,uint64_t used,uint64_t blk,int len){ // blk: closed nbhd of path minus last vertex
  cnt[len]++;
  for(int i=0;i<n;i++){int w=v^(1<<i); if(blk>>w&1)continue; if(used>>w&1)continue;
    dfs(w,used|1ULL<<w,blk|NB[v]|1ULL<<v,len+1);}
}
int main(int c,char**a){n=atoi(a[1]);for(int v=0;v<(1<<n);v++)NB[v]=nb(v);
 dfs(0,1,0,1); long t=0;for(int i=1;i<64;i++)if(cnt[i]){printf("%d %ld\n",i,cnt[i]);t+=cnt[i];}printf("total %ld\n",t);}
