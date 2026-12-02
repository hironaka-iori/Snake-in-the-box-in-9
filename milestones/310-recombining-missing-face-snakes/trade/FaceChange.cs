using System;
using System.Linq;
using System.IO;
using System.Collections.Generic;

partial class Trade {
 static bool[] fixedSet=new bool[512];
 static int[] marked,starting,problem;
 static uint frame;
 static int dropLimit,overlap,leafLimit,leavesThisFrame,gain,optional;
 static long cutSteps;
 static long frames,explored,forests,forestsTooSplit,frameCaps;
 static Dictionary<string,long> profile=new Dictionary<string,long>();
 static HashSet<string> examined=new HashSet<string>();
 static List<int> OpenPorts(List<int> linear){
   var degrees=new int[512];var comp=new int[512];
   for(int c=0;c<parts;c++)for(int j=first[c];j<=last[c];j++){
     int v=linear[j];comp[v]=c;for(int a=0;a<9;a++)degrees[nb[v,a]]++;
   }
   int minimum=10000;var bestCuts=new List<int>();
   for(int c=0;c<parts;c++){
     var cuts=new HashSet<int>();int open=0;
     foreach(int tip in new int[]{linear[first[c]],linear[last[c]]}){
       if(tip>=32)cuts.Add(tip);
       for(int a=0;a<9;a++){
         int z=nb[tip,a];if(z<32 || fixedSet[z])continue;int d=degrees[z];bool viable=d==1;
         for(int b=0;b<9;b++){
           int t=nb[z,b];if(t==tip || !fixedSet[t])continue;
           if(d==2 && comp[t]!=c && degrees[t]<=1)viable=true;
           if(t>=32)cuts.Add(t);
         }
         if(viable)open++;
       }
     }
     if(open<minimum && cuts.Count>0){
        minimum=open;bestCuts=cuts.OrderBy(x=>degrees[x]).ThenBy(x=>x).ToList();
     }
   }
   return bestCuts;
 }
 static void Rebuild(int depth,List<int> omitted,int extras){
   if(halt || leavesThisFrame>=leafLimit)return;
   string key=String.Join(",",omitted.OrderBy(x=>x));
   if(!examined.Add(key))return;
   explored++;
   foreach(int x in problem)if(fixedSet[x]){
     int degree=0;for(int a=0;a<9;a++)if(fixedSet[nb[x,a]])degree++;
     if(degree<=2)continue;
     if(depth>=dropLimit)return;
     if(x>=32)TryDrop(x,depth,omitted,extras);
     for(int a=0;a<9;a++){int y=nb[x,a];if(y>=32 && fixedSet[y])TryDrop(y,depth,omitted,extras);}
     return;
   }
   int size=0;var usedNow=new bool[512];var linear=new List<int>();parts=0;
   foreach(int v in marked)if(fixedSet[v])size++;
   foreach(int v in marked)if(fixedSet[v] && !usedNow[v]){
     int deg=0;for(int a=0;a<9;a++)if(fixedSet[nb[v,a]])deg++;
     if(deg>1)continue;
     first[parts]=linear.Count;int x=v;
     while(x>=0){linear.Add(x);usedNow[x]=true;int next=-1;
       for(int a=0;a<9;a++){int z=nb[x,a];if(fixedSet[z] && !usedNow[z]){next=z;break;}}
       x=next;
     }
     last[parts++]=linear.Count-1;
   }
   if(linear.Count!=size){
     if(depth==dropLimit)return;
     int x=marked.First(v=>fixedSet[v] && !usedNow[v]);
     var cycle=new List<int>();
     while(x>=0){cycle.Add(x);usedNow[x]=true;int y=-1;
       for(int a=0;a<9;a++){int z=nb[x,a];if(fixedSet[z] && !usedNow[z]){y=z;break;}}x=y;}
     foreach(int z in cycle)if(z>=32)TryDrop(z,depth,omitted,extras);
     return;
   }
   leavesThisFrame++;forests++;
   string signature=depth+","+parts;long multiplicity;profile.TryGetValue(signature,out multiplicity);profile[signature]=multiplicity+1;
   B=starting.Length-1+gain+1-size;
   if(parts>8 || parts-1>B){forestsTooSplit++;return;}
   donor=linear.ToArray();foreach(int z in donor)Put(z,true);chartStates=0;timeout=false;charts++;
   for(int c=0;c<parts && !timeout && !halt;c++)for(int s=0;s<(first[c]==last[c]?1:2) && !timeout && !halt;s++){
     int i=s==0?first[c]:last[c],len=last[c]-first[c]+1;
     for(int j=0;j<len;j++)path[B+j]=donor[i+(s==0?j:-j)];
     Walk(B+len-1,B,((1<<parts)-1)^(1<<c));
   }
   if(timeout)caps++;
   foreach(int z in donor)Put(z,false);
   if(extras<optional && depth<dropLimit && parts>1 && !halt){
     var cuts=OpenPorts(linear);
     foreach(int z in cuts){if(leavesThisFrame>=leafLimit || halt)break;++cutSteps;TryDrop(z,depth,omitted,extras+1);}
   }
 }
 static void TryDrop(int z,int depth,List<int> omitted,int extras){
   fixedSet[z]=false;omitted.Add(z);Rebuild(depth+1,omitted,extras);omitted.RemoveAt(omitted.Count-1);fixedSet[z]=true;
 }
 public static void Main(string[] args){
   var bank=File.ReadAllLines(args[0]).Select(x=>Array.ConvertAll(x.Split(','),int.Parse)).ToArray();
   var masks=File.ReadAllLines(args[2]).Select(uint.Parse).ToArray();
   overlap=int.Parse(args[3]);dropLimit=int.Parse(args[4]);gain=int.Parse(args[5]);threshold=int.Parse(args[6]);chartCap=int.Parse(args[7]);leafLimit=int.Parse(args[8]);listLimit=600;optional=int.Parse(args[9]);
   for(int v=0;v<512;v++)for(int a=0;a<9;a++)nb[v,a]=v^(1<<a);
   best=bank.Max(q=>q.Length-1);
   using(wr=new StreamWriter(args[1])){
    for(donorID=0;donorID<bank.Length && !halt;donorID++){
      starting=bank[donorID];uint original=0;foreach(int v in starting)if(v<32)original|=1U<<v;
      foreach(uint candidate in masks){
        if(halt)break;frame=candidate;uint common=original&frame;int number=0;while(common!=0){common&=common-1;number++;}
        if(number<overlap || original==frame)continue;frames++;
        Array.Clear(fixedSet,0,512);foreach(int v in starting)if(v>=32)fixedSet[v]=true;
        for(int v=0;v<32;v++)if((frame&(1U<<v))!=0)fixedSet[v]=true;
        marked=Enumerable.Range(0,512).Where(v=>fixedSet[v]).ToArray();
        problem=marked.Where(v=>Enumerable.Range(0,9).Count(a=>fixedSet[nb[v,a]])>2).ToArray();
        examined.Clear();leavesThisFrame=0;Rebuild(0,new List<int>(),0);if(leavesThisFrame>=leafLimit)frameCaps++;
      }
    }
    foreach(var cell in profile)wr.WriteLine("PROFILE "+cell.Key+" "+cell.Value);
    wr.WriteLine("TOTAL "+frames+" "+explored+" "+forests+" "+forestsTooSplit+" "+frameCaps+" "+charts+" "+caps+" "+states+" "+cutSteps+" "+best);
   }
 }
}
