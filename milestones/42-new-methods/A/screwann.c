/* Screw-periodic snake annealer.
   State: word t[0..m-1] of coordinates (m varies in [mmin,mmax]) and a fixed coordinate
   permutation pi. The infinite walk has transitions T_p = pi^{floor(p/m)}(t[p mod m]) from v_0=0;
   equivalently v_{p+m} = g(v_p), g(x)=P(x)^mask, mask = xor of the word.
   Score = longest window of consecutive walk vertices inducing a path (a snake).
   Moves: change one letter, swap two letters, insert a letter, delete a letter.
   Usage: screwann n perm(c0,c1,..) mmin mmax seconds seed T0 T1 report  */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define MAXM 400
#define MAXW 12000
int n, perm[16], pipow[64][16], ordpi, mmin, mmax;
unsigned long long rs;
static inline unsigned long long rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static inline double urand(){ return (rnd()>>11)*(1.0/9007199254740992.0); }
int walk[MAXW+512], cnt[1<<12];
int bestl, bests; int Ntgt=0; int touched[MAXW+512];
int conflicts(const int *t, int m){
  int v=0; walk[0]=0; int nt=0;
  for(int p=0;p<Ntgt;p++){ int i=(p/m)%ordpi; v^=1<<pipow[i][t[p%m]]; walk[p+1]=v; }
  long c=0;
  for(int p=0;p<=Ntgt;p++){ int u=walk[p]; c+=cnt[u]; for(int b=0;b<n;b++) c+=cnt[u^(1<<b)]; cnt[u]++; }
  for(int p=0;p<=Ntgt;p++) cnt[walk[p]]=0;
  return (int)(c-Ntgt);
}
int eval(const int *t, int m, int report, int *outstart){
  if(Ntgt){ *outstart=0; return -conflicts(t,m); }
  /* period of walk: m * ord(g), cap */
  int mask=0; for(int i=0;i<m;i++) mask^=1<<t[i];
  /* order of g on whole space: compute g^k(0) and P^k */
  int L = m*ordpi*2; /* g^(2*ordpi) = id always (g^ordpi is a translation) */
  if(L>MAXW) L=MAXW;
  int tot = L + 260; if(tot>MAXW+500) tot=MAXW+500;
  int v=0; walk[0]=0;
  for(int p=0;p<tot-1;p++){ int i=(p/m)%ordpi; v^=1<<pipow[i][t[p%m]]; walk[p+1]=v; }
  int l=0, best=0, bst=0;
  for(int r=0;r<tot;r++){
    int u=walk[r];
    for(;;){
      if(l==r) break;
      int ok = cnt[u]==0;
      if(ok){ int nb=0; for(int c=0;c<n;c++) nb+=cnt[u^(1<<c)]; ok = (nb==1); }
      if(ok) break;
      cnt[walk[l]]--; l++;
    }
    cnt[u]++;
    if(r-l>best){best=r-l; bst=l;}
  }
  for(int p=l;p<tot;p++) cnt[walk[p]]--;
  *outstart=bst;
  return best;
}
int main(int argc,char**argv){
  n=atoi(argv[1]); { char*s=argv[2]; for(int c=0;c<n;c++){ perm[c]=strtol(s,&s,10); if(*s==',')s++; } }
  mmin=atoi(argv[3]); mmax=atoi(argv[4]); double secs=atof(argv[5]); rs=atoll(argv[6])*2654435761ULL+12345;
  double T0=atof(argv[7]), T1=atof(argv[8]); int report=atoi(argv[9]); if(argc>10) Ntgt=atoi(argv[10]);
  for(int c=0;c<n;c++) pipow[0][c]=c;
  ordpi=0; for(int i=1;i<64;i++){ int id=1; for(int c=0;c<n;c++){ pipow[i][c]=perm[pipow[i-1][c]]; if(pipow[i][c]!=c) id=0;} if(id){ordpi=i;break;} }
  int t[MAXM], m=(mmin+mmax)/2, nt[MAXM], nm;
  for(int i=0;i<m;i++) t[i]=rnd()%n;
  int st; int cur=eval(t,m,0,&st); int gbest=-1000000000; double curs=cur;
  clock_t c0=clock(); long it=0;
  while(1){
    if((it&1023)==0){ double el=(double)(clock()-c0)/CLOCKS_PER_SEC; if(el>secs) break; }
    double el=(double)(clock()-c0)/CLOCKS_PER_SEC; double T=T0*pow(T1/T0, el/secs);
    it++;
    memcpy(nt,t,sizeof(int)*m); nm=m;
    int r100=rnd()%100;
    if(r100<35){ if(nm<2) continue; int a=rnd()%(nm-1); int x=nt[a]; nt[a]=nt[a+1]; nt[a+1]=x; if(x==nt[a]) continue; }
    else if(r100<55){ if(nm+2>mmax) continue; int a=rnd()%(nm+1); int d=1+rnd()%6; int b=a+d; if(b>nm) b=nm; int c=rnd()%n;
        /* insert c at a and at b (b in original indexing) */
        int k=0; int tmp[MAXM]; for(int i=0;i<=nm;i++){ if(i==a) tmp[k++]=c; if(i==b) tmp[k++]=c; if(i<nm) tmp[k++]=nt[i]; }
        memcpy(nt,tmp,sizeof(int)*k); nm=k; }
    else if(r100<75){ if(nm-2<mmin) continue; int a=rnd()%nm; int b=-1; for(int j=a+1;j<nm&&j<=a+7;j++) if(nt[j]==nt[a]){b=j;break;} if(b<0) continue;
        int k=0; for(int i=0;i<nm;i++) if(i!=a&&i!=b) nt[k++]=nt[i]; nm=k; }
    else if(r100<95){ int a=rnd()%nm; int b=a+1+rnd()%5; if(b>=nm) continue; int x=nt[a]; nt[a]=nt[b]; nt[b]=x; if(x==nt[a]) continue; }
    else { nt[rnd()%nm]=rnd()%n; }
    int s2; int sc=eval(nt,nm,0,&s2);
    if(sc>=cur || urand()<exp((sc-cur)/T)){
      memcpy(t,nt,sizeof(int)*nm); m=nm; cur=sc;
      if(cur>gbest){ gbest=cur;
        if(Ntgt && cur==0){ printf("BEST %d m=%d it=%ld :",Ntgt,m,it); for(int p=0;p<=Ntgt;p++) printf(" %d",walk[p]); printf("\n"); fflush(stdout); break; }
        if(!Ntgt && cur>=report){ eval(t,m,0,&st); printf("BEST %d m=%d it=%ld :",cur,m,it); for(int p=st;p<=st+cur;p++) printf(" %d",walk[p]); printf("\n"); fflush(stdout);} }
    }
  }
  fprintf(stderr,"done best=%d it=%ld\n",gbest,it);
  printf("FINAL %d\n",gbest);
}
