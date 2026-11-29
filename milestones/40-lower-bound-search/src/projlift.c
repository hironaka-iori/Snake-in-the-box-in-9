/* Annealing over contracted eight-dimensional projections (Round 286 lifting criterion).
 *
 * State: a simple path q[0..m] in Q8 (chords allowed).  Its exact best lift to Q9 is
 * m + |D|, where D is a set of positions visited in both faces such that
 *   (1) no two consecutive positions are in D,
 *   (2) no chord endpoint is in D,
 *   (3) every chord has an odd number of positions of D strictly between its endpoints.
 * Chord endpoints ("marked" sites) get face bits; a chord forces opposite faces and two
 * consecutive marked sites force equal faces (union-find with parity).  A gap of t>=1
 * unmarked sites between marked sites holds at most c=ceil(t/2) doubled sites, and the
 * count's parity must equal the face difference of its two bounding marks, so it loses
 * 0 or 1.  The face colouring of the components is optimised exactly when there are few
 * components, else by greedy single flips (a valid lower bound: the lift is constructed).
 * End gaps are free.
 *
 * Moves on the Q8 path: extend/retract an end, backbite at an end, corner flip at an
 * interior site, insert/remove a square detour.  Energy = -(lift length).
 * Every lift of >= REPORT edges is constructed in Q9 and checked pairwise before printing.
 *
 * usage: projlift -s SEED -t SECONDS -T TEMP -r REPORT -i INIT_FILE -o OUT
 *   INIT_FILE: lines of Q9 vertex lists (e.g. bank snakes); one is chosen at random with
 *   a random projection axis.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <stdint.h>

#define MAXM 256
static uint64_t rs;
static inline uint64_t rnd(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static inline double urand(void){return (rnd()>>11)*(1.0/9007199254740992.0);}

static int p[MAXM+2], m;      /* path p[0..m] */
static int pos[256];

/* ---- evaluation ---- */
static int par[MAXM+2], rk[MAXM+2], pp[MAXM+2]; /* union find with parity to parent */
static int findp(int x,int *px){int s=0;while(par[x]!=x){s^=pp[x];x=par[x];}*px=s;return x;}
static int unite(int a,int b,int d){int pa,pb;int ra=findp(a,&pa),rb=findp(b,&pb);
  if(ra==rb)return ((pa^pb)==d);
  if(rk[ra]<rk[rb]){int t=ra;ra=rb;rb=t;}
  par[rb]=ra;pp[rb]=pa^pb^d;if(rk[ra]==rk[rb])rk[ra]++;return 1;}

static int marked[MAXM+2], mk[MAXM+2], nmk;
static int face_of[MAXM+2];   /* final face of each marked position */
static int best_D[MAXM+2];    /* doubled flags for construction */

/* returns lift length, or -1 if no lift exists; if build, fills best_D and face info */
static int eval(int build){
  nmk=0;
  for(int i=0;i<=m;i++){
    int v=p[i],mkd=0;
    for(int b=0;b<8;b++){int j=pos[v^(1<<b)];if(j>=0&&(j>i+1||j<i-1)){mkd=1;break;}}
    marked[i]=mkd; if(mkd)mk[nmk++]=i;
  }
  if(nmk==0){ if(build){for(int i=0;i<=m;i++)best_D[i]=!(i&1);} return m+(m+2)/2; }
  for(int i=0;i<=m;i++){par[i]=i;rk[i]=0;pp[i]=0;}
  for(int s=0;s<nmk;s++){int i=mk[s],v=p[i];
    for(int b=0;b<8;b++){int j=pos[v^(1<<b)];if(j>i+1){if(!unite(i,j,1))return -1;}}
    if(s+1<nmk&&mk[s+1]==i+1){if(!unite(i,i+1,0))return -1;}
  }
  /* components */
  static int cid[MAXM+2],cpar[MAXM+2];int nc=0;static int rootc[MAXM+2];
  for(int i=0;i<=m;i++)rootc[i]=-1;
  for(int s=0;s<nmk;s++){int px;int r=findp(mk[s],&px);if(rootc[r]<0)rootc[r]=nc++;cid[s]=rootc[r];cpar[s]=px;}
  /* gaps */
  int base=m; base+=(mk[0]+1)/2; base+=(m-mk[nmk-1]+1)/2;
  static int ga[MAXM],gb[MAXM],gw[MAXM];int ng=0; int fixedloss=0;
  for(int s=0;s+1<nmk;s++){int t=mk[s+1]-mk[s]-1;if(t<=0)continue;int c=(t+1)/2;base+=c;
    /* want face(s) xor face(s+1) == c&1 ; face = col[cid]^cpar */
    int want=(c&1)^cpar[s]^cpar[s+1]; /* need col[a]^col[b]==want */
    if(cid[s]==cid[s+1]){ if(want!=0)fixedloss++; }
    else{ga[ng]=cid[s];gb[ng]=cid[s+1];gw[ng]=want;ng++;}
  }
  static int col[MAXM+2],bestcol[MAXM+2];int bestloss;
  if(nc<=14){
    bestloss=1<<30;int lim=1<<(nc-1);
    for(int msk=0;msk<lim;msk++){int L=0;
      for(int g=0;g<ng;g++)L+=(((msk>>ga[g])^(msk>>gb[g]))&1)!=gw[g];
      if(L<bestloss){bestloss=L;for(int c=0;c<nc;c++)bestcol[c]=(msk>>c)&1;}}
  }else{
    for(int c=0;c<nc;c++)col[c]=0;
    int L=0;for(int g=0;g<ng;g++)L+=(col[ga[g]]^col[gb[g]])!=gw[g];
    int imp=1;while(imp){imp=0;for(int c=0;c<nc;c++){int d=0;
      for(int g=0;g<ng;g++)if(ga[g]==c||gb[g]==c){int now=(col[ga[g]]^col[gb[g]])!=gw[g];d+=now?-1:1;}
      if(d<0){col[c]^=1;L+=d;imp=1;}}}
    bestloss=L;for(int c=0;c<nc;c++)bestcol[c]=col[c];
  }
  int len=base-fixedloss-bestloss;
  if(build){
    for(int i=0;i<=m;i++)best_D[i]=0;
    for(int s=0;s<nmk;s++)face_of[mk[s]]=bestcol[cid[s]]^cpar[s];
    /* left end gap: positions 0..mk[0]-1, take alternate from mk[0]-1 downward */
    for(int i=mk[0]-1;i>=0;i-=2)best_D[i]=1;
    for(int i=mk[nmk-1]+1;i<=m;i+=2)best_D[i]=1;
    for(int s=0;s+1<nmk;s++){int a=mk[s],b=mk[s+1],t=b-a-1;if(t<=0)continue;int c=(t+1)/2;
      int need=face_of[a]^face_of[b];int d=((c&1)==need)?c:c-1;
      for(int k=0,i=a+1;k<d;k++,i+=2)best_D[i]=1;}
  }
  return len;
}

static int out9[2*MAXM+4];
static int build9(void){ /* returns number of vertices; face bit = bit 8 */
  eval(1);
  int n=0;
  /* determine starting face: walk back from first mark */
  int face;
  if(nmk==0)face=0;
  else{int f=face_of[mk[0]];for(int i=mk[0]-1;i>=0;i--)if(best_D[i])f^=1;face=f;}
  for(int i=0;i<=m;i++){
    out9[n++]=p[i]|(face<<8);
    if(best_D[i]){face^=1;out9[n++]=p[i]|(face<<8);}
  }
  return n;
}
static int check9(int *s,int n){
  static int idx[512];for(int i=0;i<512;i++)idx[i]=-1;
  for(int i=0;i<n;i++){if(idx[s[i]]>=0)return 0;idx[s[i]]=i;}
  for(int i=0;i<n;i++)for(int b=0;b<9;b++){int j=idx[s[i]^(1<<b)];if(j>=0&&j!=i-1&&j!=i+1)return 0;}
  for(int i=0;i+1<n;i++){int x=s[i]^s[i+1];if(x&(x-1))return 0;}
  return 1;
}

/* ---- moves (each saves state for undo) ---- */
static int sp[MAXM+2],sm;
static void save(void){memcpy(sp,p,sizeof(int)*(m+1));sm=m;}
static void restore(void){for(int i=0;i<=m;i++)pos[p[i]]=-1;m=sm;memcpy(p,sp,sizeof(int)*(m+1));for(int i=0;i<=m;i++)pos[p[i]]=i;}
static void reindex(int a,int b){for(int i=a;i<=b;i++)pos[p[i]]=i;}
static void reverse_all(void){for(int i=0,j=m;i<j;i++,j--){int t=p[i];p[i]=p[j];p[j]=t;}reindex(0,m);}

static int move(void){
  int r=rnd()%100;
  int end=rnd()&1; if(end)reverse_all(); /* operate at the tail */
  if(r<15){ /* extend tail */
    if(m>=MAXM-1)return 0;int v=p[m],b=rnd()%8,u=v^(1<<b);if(pos[u]>=0)return 0;
    p[++m]=u;pos[u]=m;return 1;}
  if(r<25){ if(m<4)return 0;pos[p[m]]=-1;m--;return 1;}  /* retract tail */
  if(r<45){ /* backbite at tail */
    int v=p[m],b=rnd()%8,k=pos[v^(1<<b)];if(k<0||k>=m-1)return 0;
    for(int i=k+1,j=m;i<j;i++,j--){int t=p[i];p[i]=p[j];p[j]=t;}reindex(k+1,m);return 1;}
  if(r<75){ /* corner flip */
    if(m<2)return 0;int i=1+rnd()%(m-1);int a=p[i-1],c=p[i+1],x=a^c;if(!x||(x&(x-1)))return 0;
    int u=a^c^p[i]; /* other common neighbour */ if(pos[u]>=0)return 0;
    pos[p[i]]=-1;p[i]=u;pos[u]=i;return 1;}
  if(r<90){ /* insert square detour between i,i+1 */
    if(m>=MAXM-3||m<1)return 0;int i=rnd()%m;int a=p[i],c=p[i+1];int b=rnd()%8;int d=1<<b;if(d==(a^c))return 0;
    int u=a^d,w=c^d;if(pos[u]>=0||pos[w]>=0)return 0;
    for(int j=m;j>i;j--)p[j+2]=p[j];p[i+1]=u;p[i+2]=w;m+=2;reindex(i+1,m);return 1;}
  { /* remove a square detour i..i+3 */
    if(m<6)return 0;int i=rnd()%(m-2);int a=p[i],c=p[i+3],x=a^c;if(!x||(x&(x-1)))return 0;
    pos[p[i+1]]=-1;pos[p[i+2]]=-1;for(int j=i+3;j<=m;j++)p[j-2]=p[j];m-=2;reindex(i+1,m);return 1;}
}

int main(int argc,char**argv){
  uint64_t seed=1;double tl=60,T=0.5;int rep=191;const char*init=NULL,*outf="projlift.out";
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"-s"))seed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-t"))tl=atof(argv[++i]);
    else if(!strcmp(argv[i],"-T"))T=atof(argv[++i]);
    else if(!strcmp(argv[i],"-r"))rep=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-i"))init=argv[++i];
    else if(!strcmp(argv[i],"-o"))outf=argv[++i];}
  rs=seed*0x9E3779B97F4A7C15ULL+12345;for(int i=0;i<10;i++)rnd();
  for(int i=0;i<256;i++)pos[i]=-1;
  /* init */
  m=0;p[0]=0;pos[0]=0;
  if(init){FILE*f=fopen(init,"r");static char line[8192];int nl=0;
    while(fgets(line,sizeof line,f))nl++;
    int pick=rnd()%nl;rewind(f);for(int k=0;k<=pick;k++)if(!fgets(line,sizeof line,f))break;fclose(f);
    char*s=strchr(line,':');s=s?s+1:line;int v9[600],n9=0;char*tok=strtok(s," \t\n");
    while(tok){v9[n9++]=atoi(tok);tok=strtok(0," \t\n");}
    int ax=rnd()%9;m=-1;
    for(int i=0;i<n9;i++){int v=v9[i];int w=(v&((1<<ax)-1))|((v>>(ax+1))<<ax);
      if(m<0||p[m]!=w){p[++m]=w;}}
    for(int i=0;i<=m;i++)pos[p[i]]=i;
    fprintf(stderr,"init line %d axis %d m=%d lift=%d\n",pick,ax,m,eval(0));
  }
  FILE*fo=fopen(outf,"a");
  int cur=eval(0);if(cur<0)cur=0;int best=cur;
  clock_t t0=clock();long it=0;
  while(1){
    if((it&1023)==0&&(double)(clock()-t0)/CLOCKS_PER_SEC>tl)break;
    it++;
    save();
    if(!move()){restore();continue;}
    int L=eval(0);
    if(L<0){restore();continue;}
    int dE=cur-L;
    if(dE<=0||urand()<exp(-dE/T)){cur=L;
      if(L>best||(L>=rep&&L>=best)){
        int n=build9();
        if(n-1!=L||!check9(out9,n)){fprintf(stderr,"BUILD MISMATCH L=%d n=%d\n",L,n);}
        else{ if(L>best){best=L;fprintf(stderr,"it %ld best %d (m=%d)\n",it,best,m);}
          if(L>=rep){fprintf(fo,"BEST v=%d edges=%d m=%d it=%ld :",n,n-1,m,it);for(int i=0;i<n;i++)fprintf(fo," %d",out9[i]);fprintf(fo,"\n");fflush(fo);}
        }
      }
    }else restore();
  }
  fprintf(stderr,"done it=%ld best=%d\n",it,best);
  return 0;
}
