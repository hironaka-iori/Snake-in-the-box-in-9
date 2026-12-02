using System;
using System.Linq;
using System.IO;
using System.Collections.Generic;

partial class Trade {
 static int[] donor,contacts=new int[512],path=new int[540],first=new int[260],last=new int[260];
 static bool[] taken=new bool[512];static int[,] nb=new int[512,9];
 static int parts,B,D,baseline,threshold,best,listLimit,chartCap,donorID;
 static long states,chartStates,caps,charts,totalComplete,randomCharts;
 static bool timeout,halt;
 static Random rng;static StreamWriter wr;static HashSet<ulong> keys=new HashSet<ulong>();
 static void Put(int x,bool on){taken[x]=on;for(int a=0;a<9;a++)contacts[nb[x,a]]+=on?1:-1;}
 static bool Fresh(int z){return z>=32 && !taken[z];}
 static bool Adj(int a,int b){int x=a^b;return x!=0 && (x&(x-1))==0;}
 static bool Enter(){states++;if(++chartStates>chartCap){timeout=true;return false;}return !halt;}
 static void Save(int lo,int hi){
   if(hi-lo<threshold)return;totalComplete++;
   if(hi-lo<=best && keys.Count>=listLimit)return;
   ulong h=0,g=0;for(int x=lo+1;x<=hi;x++){h=unchecked(h*1000003UL+(ulong)(path[x]^path[x-1]));g=unchecked(g*1000003UL+(ulong)(path[hi+lo-x]^path[hi+lo-x+1]));}
   if(!keys.Add(Math.Min(h,g)))return;
   var q=new int[hi-lo+1];Array.Copy(path,lo,q,0,q.Length);
   wr.WriteLine("PATH "+donorID+" "+String.Join(",",q));if(hi-lo>best){best=hi-lo;wr.Flush();}
   if(best>=192)halt=true;
 }
 static void Right(int lo,int hi,int left){
   if(!Enter())return;Save(lo,hi);if(left==0 || halt)return;
   for(int a=0;a<9 && !timeout && !halt;a++){int z=nb[path[hi],a];if(!Fresh(z)||contacts[z]!=1)continue;
     path[hi+1]=z;Put(z,true);Right(lo,hi+1,left-1);Put(z,false);}
 }
 static void Ends(int lo,int hi,int left){
   if(!Enter())return;Right(lo,hi,left);if(left==0 || timeout || halt)return;
   for(int a=0;a<9 && !timeout && !halt;a++){int z=nb[path[lo],a];if(!Fresh(z)||contacts[z]!=1)continue;
     path[lo-1]=z;Put(z,true);Ends(lo-1,hi,left-1);Put(z,false);}
 }
 static void Walk(int hi,int remain,int missing){
   if(!Enter())return;if(missing==0){Ends(B,hi,remain);return;}
   if(remain==0)return;
   int t=path[hi];
   for(int a=0;a<9 && !timeout && !halt;a++){int z=nb[t,a],degree=contacts[z];if(!Fresh(z) || degree>2)continue;
     path[hi+1]=z;Put(z,true);
     if(degree==1)Walk(hi+1,remain-1,missing);
     else if(degree==2){
       for(int c=0;c<parts && !timeout && !halt;c++){
         int bit=1<<c;if((missing&bit)==0)continue;
         for(int s=0;s<(first[c]==last[c]?1:2) && !timeout && !halt;s++){
           int i=s==0?first[c]:last[c],len=last[c]-first[c]+1;
           if(!Adj(z,donor[i]))continue;
           for(int j=0;j<len;j++)path[hi+2+j]=donor[i+(s==0?j:-j)];
           Walk(hi+1+len,remain-1,missing^bit);
         }
       }
     }
     Put(z,false);
   }
 }
 static void Components(int[] excluded){
   charts++;chartStates=0;timeout=false;parts=0;int start=0;
   foreach(int x in excluded){
     if(x>start){first[parts]=start;last[parts++]=x-1;}start=x+1;
     Put(donor[x],false);
   }
   if(start<donor.Length){first[parts]=start;last[parts++]=donor.Length-1;}
   for(int c=0;c<parts && !timeout && !halt;c++){
     for(int s=0;s<(first[c]==last[c]?1:2) && !timeout && !halt;s++){
       int i=s==0?first[c]:last[c],len=last[c]-first[c]+1;
       for(int j=0;j<len;j++)path[B+j]=donor[i+(s==0?j:-j)];
       Walk(B+len-1,B,((1<<parts)-1)^(1<<c));
     }
   }
   if(timeout)caps++;
   foreach(int x in excluded)Put(donor[x],true);
 }
 public static void Main(string[] args){
   var bank=File.ReadAllLines(args[0]).Select(x=>Array.ConvertAll(x.Split(','),int.Parse)).ToArray();
   D=int.Parse(args[2]);B=D+int.Parse(args[3]);listLimit=int.Parse(args[4]);threshold=int.Parse(args[5]);
   chartCap=int.Parse(args[6]);randomCharts=int.Parse(args[7]);rng=new Random(int.Parse(args[8]));
   best=bank.Max(q=>q.Length-1);for(int x=0;x<512;x++)for(int a=0;a<9;a++)nb[x,a]=x^(1<<a);
   using(wr=new StreamWriter(args[1])){
    for(donorID=0;donorID<bank.Length && !halt;donorID++){
      donor=bank[donorID];baseline=donor.Length-1;foreach(int v in donor)Put(v,true);
      int[] eligible=Enumerable.Range(0,donor.Length).Where(i=>donor[i]>=32).ToArray();
      if(randomCharts>0){
        for(int t=0;t<randomCharts && !halt;t++){var xs=new HashSet<int>();while(xs.Count<D)xs.Add(eligible[rng.Next(eligible.Length)]);var a=xs.ToArray();Array.Sort(a);Components(a);}
      }else if(D==1){foreach(int i in eligible){Components(new int[]{i});if(halt)break;}}
      else if(D==2){
        for(int i=0;i<eligible.Length && !halt;i++)for(int j=i+1;j<eligible.Length && !halt;j++)Components(new int[]{eligible[i],eligible[j]});
      }else if(D==3){
        for(int i=0;i<eligible.Length && !halt;i++)for(int j=i+1;j<eligible.Length && !halt;j++)for(int k=j+1;k<eligible.Length && !halt;k++)Components(new int[]{eligible[i],eligible[j],eligible[k]});
      }else throw new Exception("Specify a sample for four or more deletions");
      foreach(int v in donor)Put(v,false);
    }
    wr.WriteLine("TOTAL "+charts+" "+caps+" "+states+" "+totalComplete+" "+best);
   }
 }
}
