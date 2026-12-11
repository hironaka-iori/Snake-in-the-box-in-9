#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint32_t u32; int h=5; u32 NB[32];
u32 *ul; unsigned char *ulen; int un,ucap;
static void gen(int s,int v,u32 used,u32 blk,int len){
  if(s<=v){ if(un==ucap){ucap=ucap?ucap*2:1024;ul=realloc(ul,ucap*4);ulen=realloc(ulen,ucap);} ul[un]=used;ulen[un]=len;un++;}
  for(int i=0;i<h;i++){int w=v^(1<<i); if((blk|used)>>w&1)continue; gen(s,w,used|1u<<w,blk|NB[v]|1u<<v,len+1);}
}
int main(){for(int v=0;v<32;v++){NB[v]=0;for(int i=0;i<h;i++)NB[v]|=1u<<(v^(1<<i));}
 for(int s=0;s<32;s++)gen(s,s,1u<<s,0,1);
 printf("undirected paths %d\n",un);
 {int c[40]={0};for(int i=0;i<un;i++)c[ulen[i]]++;int pos[40],t=0;for(int L=39;L>=0;L--){pos[L]=t;t+=c[L];}
  u32*nm=malloc(un*4);unsigned char*nl=malloc(un);for(int i=0;i<un;i++){int q=pos[ulen[i]]++;nm[q]=ul[i];nl[q]=ulen[i];}ul=nm;ulen=nl;}
 int D=0; long hist[40][40]={0};
 for(int a=0;a<un;a++){ if(ulen[a]<1)continue; u32 NA=ul[a]; for(int t=0;t<32;t++) if(ul[a]>>t&1) NA|=NB[t]; int best=0; for(int b=0;b<un;b++) if(!(NA&ul[b])){best=ulen[b];break;}
   hist[ulen[a]][best]++; if(ulen[a]+best>D)D=ulen[a]+best; }
 printf("D=%d\n",D); for(int L=1;L<=14;L++){printf("len %d:",L);for(int b=0;b<=14;b++)if(hist[L][b])printf(" %d:%ld",b,hist[L][b]);printf("\n");}
}
