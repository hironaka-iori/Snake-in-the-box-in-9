// F(c): max number of vertices of an induced subgraph of Q_D that is a union of at most c
// pairwise non-adjacent induced paths. Paths placed in non-increasing length order; first canonical.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64;
static int D, NV, C; static u64 FULL, nb[64], cnb[64], LO[6], HI[6];
static int best = 0;
static inline int pc(u64 x){return __builtin_popcountll(x);}
static u64 nbset(u64 X){u64 r=0;for(int b=0;b<D;b++) r|=((X&LO[b])<<(1<<b))|((X&HI[b])>>(1<<b));return r;}
static u64 flood(u64 s,u64 a){u64 r=s&a,p;do{p=r;r|=nbset(r)&a;}while(r!=p);return r;}
// max path in region (cap)
static int Xb,Xc; static u64 XR;
static void mx(int v,u64 bl,int len){ if(len>Xb)Xb=len; if(Xb>=Xc||len>=Xc)return; u64 av=XR&~bl, nx=nb[v]&av; if(!nx)return;
  if(len+pc(flood(nx,av))<=Xb)return; while(nx){int w=__builtin_ctzll(nx);nx&=nx-1; mx(w,bl|nb[v]|(1ULL<<w),len+1); if(Xb>=Xc)return;}}
static int maxpath(u64 R,int cap){XR=R;Xb=0;Xc=cap;u64 s=R;while(s){int v=__builtin_ctzll(s);s&=s-1;mx(v,1ULL<<v,1);if(Xb>=cap)break;}return Xb;}
static void level(int k, u64 R, int sum, int prev);
// enumerate paths in R with length in [1,prev], start vertex > ... (each path twice; fine)
static u64 ER; static int Ek, Esum, Eprev;
static void en(int v,u64 path,u64 bl,int len){
  // path complete option
  level(Ek+1, ER & ~(path | nbset(path)), Esum+len, len);
  if(len>=Eprev)return; u64 av=ER&~bl, nx=nb[v]&av;
  while(nx){int w=__builtin_ctzll(nx);nx&=nx-1; en(w,path|(1ULL<<w),bl|nb[v]|(1ULL<<w),len+1);}
}
static void level(int k, u64 R, int sum, int prev){
  if(sum>best){best=sum; fprintf(stderr,"best %d\n",best);}
  if(k==C || !R) return;
  int m = maxpath(R, prev);
  int rem = C-k;
  int ubd = sum + (m*rem < pc(R) ? m*rem : pc(R));
  if(ubd<=best) return;
  // save globals
  u64 sER=ER; int sk=Ek,ss=Esum,sp=Eprev;
  ER=R;Ek=k;Esum=sum;Eprev=m;
  u64 s=R; while(s){int v=__builtin_ctzll(s);s&=s-1; en(v,1ULL<<v,1ULL<<v,1);}
  ER=sER;Ek=sk;Esum=ss;Eprev=sp;
}
static int cur[64];
static void canon(int v,u64 path,u64 bl,int len,int maxbit,int L){
  if(len==L){ level(1, FULL & ~(path|nbset(path)), L, L); return; }
  for(int b=0;b<D&&b<=maxbit+1;b++){int w=v^(1<<b); if((bl>>w)&1)continue; canon(w,path|(1ULL<<w),bl|nb[v]|(1ULL<<w),len+1,b>maxbit?b:maxbit,L);}
}
int main(int a,char**v){D=atoi(v[1]);C=atoi(v[2]);NV=1<<D;FULL=NV==64?~0ULL:((1ULL<<NV)-1);
 for(int b=0;b<D;b++){LO[b]=0;for(int x=0;x<NV;x++)if(!((x>>b)&1))LO[b]|=1ULL<<x;HI[b]=FULL&~LO[b];}
 for(int x=0;x<NV;x++){nb[x]=0;for(int b=0;b<D;b++)nb[x]|=1ULL<<(x^(1<<b));cnb[x]=nb[x]|(1ULL<<x);}
 int Lmax = atoi(v[3]);
 for(int L=Lmax; L>=1; L--){ if(L*C<=best) break; canon(0,1,1,1,-1,L); fprintf(stderr,"L=%d done best %d\n",L,best);}
 printf("D=%d c=%d F=%d\n",D,C,best);}
