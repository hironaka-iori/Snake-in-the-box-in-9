using System;
using System.IO;
using System.Linq;

// Values below 32 form the distinguished five-face.
partial class Colour {
 static int n=9,target=192,best,core,left0,right0,budget;static long calls,total,caps,skip,starts;
 static readonly int[] path=new int[540],contacts=new int[512],pop=new int[512];static readonly bool[] taken=new bool[512];
 static uint required;static uint[] obligations=new uint[512];static bool stopped;
 static StreamWriter output;
 static int source,offset;
 static void Put(int x,bool on){taken[x]=on;for(int a=0;a<9;a++)contacts[x^(1<<a)]+=on?1:-1;}
 static uint Remove(uint missing,int z){return z<32?missing&~(1U<<z):missing;}
 static bool Legal(int x){return !taken[x] && contacts[x]==1 && (x>=32 || (required&(1U<<x))!=0);}
 static void Record(int lo,int hi){
   int len=hi-lo;if(len<=best)return;best=len;var q=new int[len+1];Array.Copy(path,lo,q,0,len+1);
   output.WriteLine("PATH "+source+" "+offset+" "+(left0-lo)+" "+(hi-right0)+" "+String.Join(",",q));output.Flush();
 }
 static void Right(int lo,int hi,uint missing){
   if(++calls>budget || best>=target){stopped=true;return;}
   if((obligations[path[lo]]&missing)!=0)return;
   int len=hi-lo;if(missing==0)Record(lo,hi);
   if(len>=target)return;
   int t=path[hi],need=best+1-len;
   if(need>=6 && ((hi-right0)&3)==0 && Remaining(t,need)<need)return;
   uint forced=obligations[t]&missing;
   if((forced&(forced-1))!=0)return;
   for(int a=0;a<9 && !stopped;a++){
     int z=t^(1<<a);if(!Legal(z) || (forced!=0 && (z>=32 || (forced&(1U<<z))==0)))continue;
     path[hi+1]=z;Put(z,true);Right(lo,hi+1,Remove(missing,z));Put(z,false);
   }
 }
 static void Left(int lo,int hi,uint missing){
   if(++calls>budget || best>=target){stopped=true;return;}
   int len=hi-lo,t=path[lo],need=best+1-len;
   if(need>=6 && ((left0-lo)&3)==0){int cap=Remaining(t,need);if(cap<need && cap+Remaining(path[hi],need-cap)<need)return;}
   uint forced=obligations[t]&missing;
   if((forced&(forced-1))!=0)return;
   if(forced==0)Right(lo,hi,missing);
   if(len>=target)return;
   for(int a=0;a<9 && !stopped;a++){
     int z=t^(1<<a);if(!Legal(z) || (forced!=0 && (z>=32 || (forced&(1U<<z))==0)))continue;
     path[lo-1]=z;Put(z,true);Left(lo-1,hi,Remove(missing,z));Put(z,false);
   }
 }
 public static void Main(string[] args){
   var bank=File.ReadAllLines(args[0]);core=int.Parse(args[2]);int step=int.Parse(args[3]);budget=int.Parse(args[4]);best=int.Parse(args[5]);
   for(int i=1;i<512;i++)pop[i]=pop[i/2]+i%2;
   using(output=new StreamWriter(args[1])){
    for(source=0;source<bank.Length && best<target;source++){
      var q=Array.ConvertAll(bank[source].Split(','),int.Parse);required=0;foreach(int v in q)if(v<32)required|=1U<<v;
      for(int z=0;z<512;z++){obligations[z]=0;for(int a=0;a<n;a++){int v=z^(1<<a);if(v<32)obligations[z]|=required&(1U<<v);}}
      for(offset=0;offset+core<q.Length && best<target;offset+=step){
        starts++;left0=target-core;right0=target;uint missing=required,blocked=0;
        for(int j=0;j<=core;j++){int v=q[offset+j];path[left0+j]=v;missing=Remove(missing,v);if(j!=0 && j!=core)blocked|=obligations[v];}
        if((missing&blocked)!=0){skip++;continue;}
        for(int j=left0;j<=right0;j++)Put(path[j],true);calls=0;stopped=false;Left(left0,right0,missing);
        for(int j=0;j<=core;j++)Put(q[offset+j],false);
        total+=calls;if(calls>budget){caps++;output.WriteLine("CAP "+source+" "+offset);}
      }
    }
    output.WriteLine("TOTAL "+starts+" "+skip+" "+caps+" "+total+" "+best);
   }
 }
}
