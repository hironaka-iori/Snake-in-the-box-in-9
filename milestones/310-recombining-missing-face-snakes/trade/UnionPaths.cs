using System;
using System.Linq;
using System.IO;
using System.Collections.Generic;

class UnionPaths{
 static int[,] nb=new int[512,9];static int[] all,deg=new int[512],forcedD=new int[512],disc=new int[512],low=new int[512],push=new int[512],tag=new int[512];
 static int rootForced,forceCount,clock,stamp,cap,report,best,ia,ib,iso,limit;static bool bad,timed,stop,changed;
 static long pairs,eligible,caps,states,nodes,claws,articulations,solutions,emit;static StreamWriter wr;
 static HashSet<string> saved=new HashSet<string>();static sbyte[] current;static List<int> imposed=new List<int>();
 static void Degree(sbyte[] s,int v){int d=0,f=0;for(int a=0;a<9;a++){int z=nb[v,a];if(s[z]>0)d++;if(s[z]==2)f++;}deg[v]=d;forcedD[v]=f;}
 static int Art(int v,int p){
   disc[v]=low[v]=++clock;int sum=current[v]==2?1:0,part=0,separated=0;
   for(int a=0;a<9;a++){int z=nb[v,a];if(z==p || current[z]==0)continue;
     if(disc[z]==0){int child=Art(z,v);sum+=child;low[v]=Math.Min(low[v],low[z]);
       if(low[z]>=disc[v] && child>0){separated+=child;part++;}}
     else low[v]=Math.Min(low[v],disc[z]);
   }
   if(forceCount-(current[v]==2?1:0)-separated>0)part++;
   if(part>2)bad=true;
   if(part>=2 && current[v]==1)imposed.Add(v);
   return sum;
 }
 static string Canon(List<int> q){
   string[] code=new string[2];
   for(int s=0;s<2;s++){var axis=new Dictionary<int,char>();char next='0';var w=new char[q.Count-1];
     for(int i=0;i<w.Length;i++){int j=s==0?i:w.Length-1-i,v=q[j]^q[j+1];if(!axis.ContainsKey(v))axis[v]=next++;w[i]=axis[v];}code[s]=new string(w);}
   return String.CompareOrdinal(code[0],code[1])<0?code[0]:code[1];
 }
 static void Output(sbyte[] s,int size){
   int tip=-1,remove=-1;foreach(int v in all)if(s[v]!=0){if(deg[v]==1)tip=v;else if(s[v]==1)remove=v;}
   if(tip<0){if(remove<0 || size-2<report)return;s[remove]=0;size--;for(int a=0;a<9;a++){int z=nb[remove,a];if(s[z]>0){tip=z;break;}}}
   if(tip<0)return;var q=new List<int>();int last=-1;
   while(tip>=0){q.Add(tip);int next=-1;for(int a=0;a<9;a++){int z=nb[tip,a];if(s[z]!=0 && z!=last){next=z;break;}}last=tip;tip=next;}
   if(q.Count!=size)throw new Exception("Disconnected induced path");
   solutions++;if(emit>=limit && size-1<=best)return;if(!saved.Add(Canon(q)))return;emit++;best=Math.Max(best,size-1);
   wr.WriteLine("PATH "+ia+" "+ib+" "+iso+" "+String.Join(",",q));wr.Flush();if(size>=193)stop=true;
 }
 static int LowerBound(sbyte[] s){
   stamp++;int total=0;
   foreach(int v in all)if(s[v]==2 && deg[v]>2){bool fresh=true;
     for(int a=0;a<9;a++){int z=nb[v,a];if(s[z]==1 && tag[z]==stamp){fresh=false;break;}}
     if(fresh){total+=deg[v]-2;for(int a=0;a<9;a++){int z=nb[v,a];if(s[z]==1)tag[z]=stamp;}}
   }
   foreach(int v in all)if(s[v]==1 && deg[v]>2 && tag[v]!=stamp){
     int k=0;for(int a=0;a<9 && k<3;a++){int z=nb[v,a];if(s[z]==2 || (s[z]==1 && tag[z]!=stamp))push[k++]=z;}
     if(k==3){tag[v]=stamp;for(int i=0;i<3;i++)if(s[push[i]]==1)tag[push[i]]=stamp;total++;}
   }
   return total;
 }
 static void Search(sbyte[] s){
   if(++nodes>cap){timed=true;return;}int size=0,leaves=0,chosen=-1,score=Int32.MinValue;
   while(true){
     changed=false;size=0;leaves=0;forceCount=0;int even=0;
     foreach(int v in all)if(s[v]!=0){
       Degree(s,v);size++;if((Parity(v)&1)==0)even++;
       if(s[v]==2){rootForced=v;forceCount++;if(forcedD[v]>2 || deg[v]==0)return;if(deg[v]==1)leaves++;}
     }
     if(leaves>2 || size-1<report || 2*Math.Min(even,size-even)<report)return;
     foreach(int v in all)if(s[v]==1){
       if(deg[v]==0 || forcedD[v]>2){s[v]=0;changed=true;continue;}
       for(int a=0;a<9;a++){int z=nb[v,a];if(s[z]==2 && forcedD[z]==2){s[v]=0;changed=true;break;}}
     }
     if(changed)continue;
     foreach(int v in all)if(s[v]==2 && (deg[v]==1 || (leaves==2 && deg[v]==2))){
       for(int a=0;a<9;a++){int z=nb[v,a];if(s[z]==1){s[z]=2;changed=true;}}
     }
     if(changed)continue;
     current=s;foreach(int v in all)disc[v]=0;clock=0;bad=false;imposed.Clear();
     if(Art(rootForced,-1)!=forceCount || bad)return;
     foreach(int v in all)if(s[v]==1 && disc[v]==0){s[v]=0;changed=true;}
     foreach(int v in imposed){s[v]=2;articulations++;changed=true;}
     if(!changed)break;
   }
   int bound=LowerBound(s);if(size-bound-1<report){claws++;return;}
   bool linear=true;
   foreach(int v in all)if(s[v]!=0 && deg[v]>2){
     linear=false;
     if(s[v]==1){int val=40*(deg[v]-2)+9*forcedD[v];if(val>score){score=val;chosen=v;}}
     else for(int a=0;a<9;a++){int z=nb[v,a];if(s[z]==1){int val=55*(deg[v]-2)+10*forcedD[z]+deg[z];if(val>score){score=val;chosen=z;}}}
   }
   if(linear){Output(s,size);return;}
   if(chosen<0)throw new Exception("No branching vertex in nonpath");
   var keep=(sbyte[])s.Clone();keep[chosen]=2;s[chosen]=0;Search(s);if(!timed && !stop)Search(keep);
 }
 static int Parity(int x){x^=x>>8;x^=x>>4;x^=x>>2;x^=x>>1;return x;}
 public static void Main(string[] args){
   var bank=File.ReadAllLines(args[0]).Select(x=>Array.ConvertAll(x.Split(','),int.Parse)).ToArray();
   var other=args.Length>9?File.ReadAllLines(args[9]).Select(x=>Array.ConvertAll(x.Split(','),int.Parse)).ToArray():bank;
   uint required=args.Length>10?uint.Parse(args[10]):0;
   var maps=File.ReadAllLines(args[1]).Select(x=>Array.ConvertAll(x.Split(','),int.Parse)).ToArray();
   report=int.Parse(args[3]);cap=int.Parse(args[4]);limit=int.Parse(args[5]);int minCommon=int.Parse(args[6]),start=int.Parse(args[7]),end=Math.Min(bank.Length,int.Parse(args[8]));
   best=bank.Max(q=>q.Length-1);for(int v=0;v<512;v++)for(int a=0;a<9;a++)nb[v,a]=v^(1<<a);
   using(wr=new StreamWriter(args[2])){
     for(ia=start;ia<end && !stop;ia++)for(ib=args.Length>9?0:ia;ib<other.Length && !stop;ib++)for(iso=0;iso<maps.Length && !stop;iso++){
       pairs++;var s=new sbyte[512];foreach(int v in bank[ia])s[v]=1;int c=0;foreach(int v in other[ib]){int z=maps[iso][v];if(s[z]!=0)c++;s[z]++;}
       if(c<minCommon)continue;
       if(required!=0){
         bool present=true;for(int v=0;v<32;v++)if((required&(1U<<v))!=0){if(s[v]==0)present=false;s[v]=2;}else s[v]=0;
         if(!present)continue;
       }
       eligible++;all=Enumerable.Range(0,512).Where(v=>s[v]!=0).ToArray();nodes=0;timed=false;Search(s);states+=nodes;if(timed)caps++;
     }
     wr.WriteLine("TOTAL "+pairs+" "+eligible+" "+caps+" "+states+" "+claws+" "+articulations+" "+solutions+" "+best);
   }
 }
}
