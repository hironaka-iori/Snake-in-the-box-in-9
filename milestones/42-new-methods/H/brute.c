// brute: all snakes in Q_{D+L} from vertex 0; per light word (string of light axes), max #vertices.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128; // up to 7 dims -> 128 vertices
static int D,L,N,NV; static u128 nbm[128];
#define HS (1<<22)
static char *keys[HS]; static int val[HS];
static char word[256]; static int wl=0;
static unsigned long hsh(const char*s,int n){unsigned long h=1469598103934665603UL;for(int i=0;i<n;i++){h^=s[i];h*=1099511628211UL;}return h;}
static void upd(int len){unsigned long h=hsh(word,wl)&(HS-1);
  while(keys[h]){ if((int)strlen(keys[h])==wl && !memcmp(keys[h],word,wl)){ if(len>val[h])val[h]=len; return;} h=(h+1)&(HS-1);}
  keys[h]=malloc(wl+1); memcpy(keys[h],word,wl); keys[h][wl]=0; val[h]=len;}
static void dfs(int v,u128 bl,int len){ upd(len);
  for(int b=0;b<N;b++){int w=v^(1<<b); if((bl>>w)&1) continue;
    if(b>=D){word[wl++]='0'+(b-D);} dfs(w, bl|nbm[v]|((u128)1<<w), len+1); if(b>=D) wl--; } }
int main(int c,char**a){D=atoi(a[1]);L=atoi(a[2]);N=D+L;NV=1<<N;
 for(int v=0;v<NV;v++){nbm[v]=0;for(int b=0;b<N;b++)nbm[v]|=(u128)1<<(v^(1<<b));}
 dfs(0,1,1);
 for(int h=0;h<HS;h++) if(keys[h]) printf("%s %d\n",keys[h][0]?keys[h]:"-",val[h]);}
