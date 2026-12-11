/* Plain vertex-level DFS cross-check: max vertices of an induced path in Q_(5+D) with at most
 * C light-axis edges (axes 5..5+D-1); C<0 = unlimited.  Branch-and-bound on best found.
 * Bounds used (all valid): len + #unblocked vertices; and when C>=0:
 * len + (14 - curSegLen) + 14*(C - used)   (each Q5-fibre segment is a Q5 snake, <=14 vertices).
 * Symmetry: start at 0; heavy axes in first-use order; light axes in first-use order.
 * usage: vsnake D C [initial_best]
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n, D, C;
static unsigned char cnt[1<<12]; /* number of path vertices adjacent-or-equal (blocking count) */
static int path[1<<12], bestPath[1<<12];
static int best; static long long nodes;
static int nfree;

static void block(int v,int d){ /* add closed nbhd of v */
  if(cnt[v]==0 && d>0) nfree--; if(d<0 && cnt[v]==1) nfree++; cnt[v]+=d;
  for(int b=0;b<n;b++){int u=v^(1<<b); if(cnt[u]==0&&d>0) nfree--; if(d<0&&cnt[u]==1) nfree++; cnt[u]+=d;}
}
static void dfs(int len,int seglen,int used,int uH,int uL){
  nodes++;
  if(len>best){best=len; memcpy(bestPath,path,sizeof(int)*len);
    printf("best %d :",best); for(int i=0;i<len;i++) printf(" %d",path[i]); printf("\n"); fflush(stdout);}
  int last=path[len-1];
  /* candidate next vertices u: neighbours of last with cnt[u]==1 (only adjacent to last) */
  if(len+1+nfree <= best) return; /* next vertex has cnt 1, later ones cnt 0 now */
  if(C>=0 && len + (14-seglen) + 14*(C-used) <= best) return;
  for(int b=0;b<n;b++){
    int heavy = b<5;
    if(heavy){ if(NOSYMH && b>uH) continue; } else { int lb=b-5; if(NOSYML && lb>uL) continue; if(C>=0 && used>=C) continue; }
    int u=last^(1<<b);
    if(cnt[u]!=1) continue;
    path[len]=u;
    /* blocking: nbhd of last already counted; add closed nbhd of u */
    block(u,1);
    if(heavy) dfs(len+1,seglen+1,used,(b==uH)?uH+1:uH,uL);
    else dfs(len+1,1,used+1,uH,((b-5)==uL)?uL+1:uL);
    block(u,-1);
  }
}
int main(int argc,char**argv){
  D=atoi(argv[1]); C=atoi(argv[2]); n=5+D; best = argc>3?atoi(argv[3]):0;
  nfree=1<<n; memset(cnt,0,sizeof cnt);
  path[0]=0; block(0,1);
  dfs(1,1,0,0,0);
  printf("RESULT n=%d C=%d max_vertices=%d nodes=%lld\n",n,C,best,nodes);
  return 0;
}
