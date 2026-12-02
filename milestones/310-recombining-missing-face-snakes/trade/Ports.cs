using System;
using System.Linq;
using System.IO;
using System.Collections.Generic;

class Ports {
 class Link {public int first,last,a,b;public int[] run;public List<int> conflicts=new List<int>();public bool tail;}
 static int[] A,B,deg=new int[512],block=new int[512],side=new int[512],area=new int[512],where=new int[512];
 static int[] parent=new int[512],test=new int[512],cnt=new int[512],disabled=new int[512];
 static int[,] nb=new int[512,9];
 static bool[] picked=new bool[512],actual=new bool[512];
 static List<Link> links=new List<Link>();static List<int> common=new List<int>(),tails=new List<int>();static int[] order;
 static int components,report,cap,saveLimit,best,iA,iB,iso,minCommon,baseSize;
 static long pairs,relevant,caps,calls,totalCalls,leaves,hits,published,trees,cutByBound;
 static bool stopped,timed;static StreamWriter wr;static HashSet<ulong> seen=new HashSet<ulong>();
 static int Root(int[] p,int i){while(p[i]!=i)i=p[i];return i;}
 static void Extract(int[] q){
    for(int i=0;i<q.Length;){
      if(side[q[i]]==3){i++;continue;}
      int start=i;while(i<q.Length && side[q[i]]!=3)i++;
      var x=new Link{first=start>0?q[start-1]:-1,last=i<q.Length?q[i]:-1,run=q.Skip(start).Take(i-start).ToArray()};
      x.a=x.first<0?-1:block[x.first];x.b=x.last<0?-1:block[x.last];x.tail=x.a<0 || x.b<0;
      foreach(int v in x.run)where[v]=links.Count;
      if(x.tail)tails.Add(links.Count);
      links.Add(x);
    }
 }
 static void Build(){
   Array.Clear(deg,0,512);Array.Clear(disabled,0,512);Array.Clear(picked,0,512);
   common.Clear();tails.Clear();links.Clear();components=0;
   for(int i=0;i<A.Length;i++)if(side[A[i]]==3){
     int v=A[i];if(i==0 || side[A[i-1]]!=3)components++;
     else{deg[v]++;deg[A[i-1]]++;}block[v]=components-1;common.Add(v);
   }
   for(int i=0;i<components;i++)parent[i]=i;
   Extract(A);Extract(B);
   var conflicts=new HashSet<int>();
   foreach(int v in A)if(side[v]==1)for(int a=0;a<9;a++){int z=nb[v,a];if(side[z]!=2)continue;
     int x=where[v],y=where[z];if(conflicts.Add(x*512+y)){links[x].conflicts.Add(y);links[y].conflicts.Add(x);}}
   order=Enumerable.Range(0,links.Count).Where(i=>!links[i].tail).OrderByDescending(i=>links[i].run.Length).ToArray();
 }
 static bool Available(int i){var s=links[i];return !picked[i] && disabled[i]==0 && (s.first<0||deg[s.first]<2) && (s.last<0||deg[s.last]<2);}
 static void Change(int id,int change){
    var x=links[id];picked[id]=change==1;if(x.first>=0)deg[x.first]+=change;if(x.last>=0)deg[x.last]+=change;
    foreach(int j in x.conflicts)disabled[j]+=change;
 }
 static void Save(int size){
    if(size-1<report)return;hits++;
    if(published>=saveLimit && size-1<=best)return;
    Array.Clear(actual,0,512);foreach(int v in common)actual[v]=true;
    for(int i=0;i<links.Count;i++)if(picked[i])foreach(int v in links[i].run)actual[v]=true;
    int tip=-1;for(int v=0;v<512 && tip<0;v++)if(actual[v]){
      int d=0;for(int a=0;a<9;a++)if(actual[nb[v,a]])d++;if(d==1)tip=v;}
    var q=new List<int>();int last=-1;
    while(tip>=0){q.Add(tip);int next=-1;for(int a=0;a<9;a++){int v=nb[tip,a];if(v!=last && actual[v]){next=v;break;}}
      last=tip;tip=next;}
    if(q.Count!=size)throw new Exception("Unexpected degree or connectivity");
    ulong h=0;for(int v=0;v<512;v++)if(actual[v])h=unchecked(h*1000003UL+(ulong)(v+1));
    if(!seen.Add(h))return;published++;best=Math.Max(best,size-1);
    wr.WriteLine("PATH "+iA+" "+iB+" "+iso+" "+String.Join(",",q));wr.Flush();if(best>=192)stopped=true;
 }
 static void End(int k,int selected,int size){
    if(stopped)return;
    if(k==tails.Count || selected==2){Save(size);return;}
    int s=tails[k];if(Available(s)){Change(s,1);End(k+1,selected+1,size+links[s].run.Length);Change(s,-1);}
    End(k+1,selected,size);
 }
 static void Search(int n,int size){
    if(++calls>cap){timed=true;return;}
    if(n==1){trees++;End(0,0,size);return;}
    int tail1=0,tail2=0;
    foreach(int t in tails)if(Available(t)){int len=links[t].run.Length;if(len>tail1){tail2=tail1;tail1=len;}else if(len>tail2)tail2=len;}
    Array.Copy(parent,test,components);Array.Clear(cnt,0,components);
    int need=n-1,optimistic=size+tail1+tail2;
    foreach(int id in order)if(Available(id)){
      var s=links[id];int x=Root(parent,s.a),y=Root(parent,s.b);if(x==y)continue;cnt[x]++;cnt[y]++;
      int k=Root(test,x),l=Root(test,y);if(k!=l){test[k]=l;optimistic+=s.run.Length;need--;}
    }
    if(need!=0 || optimistic-1<report){cutByBound++;return;}
    int group=-1;
    for(int c=0;c<components;c++)if(parent[c]==c && (group<0||cnt[c]<cnt[group]))group=c;
    var tried=new List<int>();
    foreach(int id in order){
      if(stopped || timed)break;if(!Available(id))continue;var s=links[id];
      int x=Root(parent,s.a),y=Root(parent,s.b);
      if(x==y || (x!=group && y!=group))continue;
      parent[x]=y;Change(id,1);Search(n-1,size+s.run.Length);Change(id,-1);parent[x]=x;
      disabled[id]++;tried.Add(id);
    }
    foreach(int id in tried)disabled[id]--;
 }
 public static void Main(string[] args){
   var bank=File.ReadAllLines(args[0]).Select(s=>Array.ConvertAll(s.Split(','),int.Parse)).ToArray();
   var maps=File.ReadAllLines(args[1]).Select(s=>Array.ConvertAll(s.Split(','),int.Parse)).ToArray();
   report=int.Parse(args[3]);cap=int.Parse(args[4]);saveLimit=int.Parse(args[5]);minCommon=int.Parse(args[6]);best=bank.Max(q=>q.Length-1);
   int start=int.Parse(args[7]),finish=Math.Min(bank.Length,int.Parse(args[8]));
   for(int x=0;x<512;x++)for(int a=0;a<9;a++)nb[x,a]=x^(1<<a);
   using(wr=new StreamWriter(args[2])){
     for(iA=start;iA<finish && !stopped;iA++){
       A=bank[iA];
       for(iB=iA;iB<bank.Length && !stopped;iB++)for(iso=0;iso<maps.Length && !stopped;iso++){
         pairs++;Array.Clear(side,0,512);foreach(int v in A)side[v]=1;int cc=0;
         B=bank[iB].Select(x=>maps[iso][x]).ToArray();foreach(int v in B){side[v]|=2;if(side[v]==3)cc++;}
         if(cc<minCommon)continue;relevant++;Build();calls=0;timed=false;Search(components,cc);totalCalls+=calls;if(timed)caps++;
       }
     }
     wr.WriteLine("TOTAL "+pairs+" "+relevant+" "+caps+" "+totalCalls+" "+trees+" "+hits+" "+cutByBound+" "+best);
   }
 }
}
