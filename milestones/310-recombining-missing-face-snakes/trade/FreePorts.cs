using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

// One connector between two retained pieces can use arbitrary cube vertices.
partial class Ports {
 static int freeLimit;
 static long paired,freeSearches,freeNodes,freeCuts;
 static int[] contacts=new int[512],bridge=new int[32];
 static int[] chainA,chainB;static List<int[]> pieces=new List<int[]>();
 static void Place(int v,bool add){actual[v]=add;for(int a=0;a<9;a++)contacts[nb[v,a]]+=add?1:-1;}
 static bool Near(int a,int b){int v=a^b;return v!=0 && (v&(v-1))==0;}
 static int Distance(int a,int b){int v=a^b,c=0;while(v!=0){c++;v&=v-1;}return c;}
 static void FinishFree(int depth){
   int size=chainA.Length+chainB.Length+depth;if(size-1<report)return;hits++;
   if(published>=saveLimit && size-1<=best)return;
   var q=chainA.Concat(bridge.Take(depth)).Concat(chainB).ToArray();
   ulong h=0;foreach(int v in q.OrderBy(z=>z))h=unchecked(h*1000003UL+(ulong)(v+1));
   if(!seen.Add(h))return;published++;best=Math.Max(best,size-1);
   wr.WriteLine("FREE "+iA+" "+iB+" "+iso+" "+chainA.Length+" "+depth+" "+String.Join(",",q));wr.Flush();if(size>=193)stopped=true;
 }
 static void Connect(int tip,int goal,int depth){
   if(stopped || timed || ++calls>cap){if(calls>cap)timed=true;return;}freeNodes++;
   if(depth==freeLimit || depth+Distance(tip,goal)-1>freeLimit)return;
   for(int a=0;a<9 && !stopped && !timed;a++){
     int z=nb[tip,a];if(z<32 || actual[z])continue;
     if(Near(z,goal)){if(contacts[z]==2){bridge[depth]=z;FinishFree(depth+1);}continue;}
     if(contacts[z]!=1)continue;bridge[depth]=z;Place(z,true);Connect(z,goal,depth+1);Place(z,false);
   }
 }
 static void Materialise(int size){
   if(size-1+freeLimit<report)return;paired++;Array.Clear(actual,0,512);Array.Clear(contacts,0,512);
   foreach(int v in common)Place(v,true);
   for(int i=0;i<links.Count;i++)if(picked[i])foreach(int v in links[i].run)Place(v,true);
   var visited=new bool[512];pieces.Clear();
   for(int v=0;v<512;v++)if(actual[v] && !visited[v] && contacts[v]<=1){
     var run=new List<int>();int x=v,last=-1;
     while(x>=0){run.Add(x);visited[x]=true;int next=-1;for(int a=0;a<9;a++){int y=nb[x,a];if(y!=last && actual[y]){next=y;break;}}last=x;x=next;}
     pieces.Add(run.ToArray());
   }
   if(pieces.Count!=2 || pieces.Sum(x=>x.Length)!=size)throw new Exception("Retained graph does not have two path components");
   for(int x=0;x<(pieces[0].Length==1?1:2) && !stopped && !timed;x++){
    chainA=x==0?pieces[0]:pieces[0].Reverse().ToArray();
    for(int y=0;y<(pieces[1].Length==1?1:2) && !stopped && !timed;y++){
     chainB=y==0?pieces[1]:pieces[1].Reverse().ToArray();freeSearches++;Connect(chainA[chainA.Length-1],chainB[0],0);
    }
   }
 }
 static void PairTails(int k,int chosen,int size){
    if(stopped || timed)return;if(k==tails.Count || chosen==2){Materialise(size);return;}
    int t=tails[k];if(Available(t)){Change(t,1);PairTails(k+1,chosen+1,size+links[t].run.Length);Change(t,-1);}
    PairTails(k+1,chosen,size);
 }
 static void FreeSearch(int n,int size,int frozen){
   if(++calls>cap){timed=true;return;}
   if(n==1){End(0,0,size);return;}
   if(n==2){PairTails(0,0,size);return;}
   int h1=0,h2=0;foreach(int t in tails)if(Available(t)){int v=links[t].run.Length;if(v>h1){h2=h1;h1=v;}else if(v>h2)h2=v;}
   int need=n-2,upperSize=size+h1+h2+freeLimit;
   Array.Copy(parent,test,components);Array.Clear(cnt,0,components);
   foreach(int id in order)if(Available(id)){
     var s=links[id];int a=Root(parent,s.a),b=Root(parent,s.b);if(a==b || a==frozen || b==frozen)continue;
     cnt[a]++;cnt[b]++;
     if(need==0)continue;
     int x=Root(test,a),y=Root(test,b);if(x!=y){test[x]=y;upperSize+=s.run.Length;need--;}
   }
   if(need!=0 || upperSize-1<report){freeCuts++;return;}
   int group=-1;
   for(int j=0;j<components;j++)if(parent[j]==j && j!=frozen && (group<0||cnt[j]<cnt[group]))group=j;
   var tried=new List<int>();
   foreach(int id in order){
     if(stopped || timed)break;if(!Available(id))continue;var s=links[id];int x=Root(parent,s.a),y=Root(parent,s.b);
     if(x==y || x==frozen || y==frozen || (x!=group && y!=group))continue;
     parent[x]=y;Change(id,1);FreeSearch(n-1,size+s.run.Length,frozen);Change(id,-1);parent[x]=x;disabled[id]++;tried.Add(id);
   }
   if(frozen<0 && !stopped && !timed)FreeSearch(n,size,group);
   foreach(int e in tried)disabled[e]--;
 }
}
