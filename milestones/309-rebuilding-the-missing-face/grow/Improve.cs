using System;
using System.Linq;
using System.IO;
using System.Collections.Generic;

partial class GrowRare {
 static readonly int[] touches=new int[512],mid=new int[512];
 static readonly bool[] used=new bool[512];
 static readonly int[,] moveOrder=new int[512,9];
 static int least,deep,goal,limit,hit;
 static long work,bridgeTrials,bridgeHits,pivots;
 static void Put(int x,bool on){
   used[x]=on;for(int a=0;a<9;a++)touches[nei[x,a]]+=on?1:-1;
 }
 static bool Join(int tip,int k){
   if(++work>limit)return false;
   int dist=bytePop[(tip^goal)&255]+bytePop[(tip^goal)>>8];
   if(k+dist>deep)return false;
   int spin=rnd.Next(9),step=rnd.Next(2)==0?1:8;
   for(int j=0;j<9;j++){
     int z=nei[tip,moveOrder[k,(spin+j*step)%9]];
     if(z==goal || used[z] || z<32)continue;
     bool closing=Array.IndexOf(neiList[goal],z)>=0;
     if(closing){
        if(touches[z]==2 && k+2>=least && k+2<=deep){mid[k]=z;hit=k+1;return true;}
     }else if(k+2<deep && touches[z]==1){
        mid[k]=z;Put(z,true);bool found=Join(z,k+1);Put(z,false);if(found)return true;
     }
     if(work>limit)return false;
   }
   return false;
 }
 static int[][] neiList=new int[512][];
 static int[] Reroute(int[] q,bool neutral){
   for(int tries=0;tries<12;tries++){
     int gap=2+rnd.Next(tries%4==0?38:17),i=rnd.Next(Math.Max(1,q.Length-gap)),j=i+gap;
     if(j>=q.Length)continue;
     bool safe=true;
     for(int t=i+1;t<j;t++)if(q[t]<32){safe=false;break;}
     if(!safe)continue;
     Array.Clear(used,0,used.Length);Array.Clear(touches,0,touches.Length);
     for(int t=0;t<q.Length;t++)if(t<=i || t>=j)Put(q[t],true);
     goal=q[j];least=gap+(neutral?0:2);deep=gap+2*(1+rnd.Next(7));limit=3500+rnd.Next(5000);work=0;
     ++bridgeTrials;
     if(Join(q[i],0)){
       var r=new int[i+1+hit+q.Length-j];Array.Copy(q,r,i+1);Array.Copy(mid,0,r,i+1,hit);Array.Copy(q,j,r,i+1+hit,q.Length-j);
       if(r.SequenceEqual(q))continue;
       ++bridgeHits;return r;
     }
   }
   return q;
 }
 static int[] Pivot(int[] q){
    int lo=Array.FindLastIndex(q,z=>z<32)+1;
    if(q.Length-lo<2)return q;
    for(int trial=0;trial<30;trial++){
      int k=rnd.Next(lo,q.Length-1),a=rnd.Next(9),b=rnd.Next(8);if(b>=a)++b;
      int mask=(1<<a)|(1<<b),v=q[k];var r=(int[])q.Clone();bool changed=false;
      for(int i=k+1;i<q.Length;i++)if((((q[i]^v)>>a ^ (q[i]^v)>>b)&1)!=0){r[i]^=mask;changed=true;}
      if(!changed)continue;
      Array.Clear(touches,0,512);Array.Clear(used,0,512);bool valid=true;
      for(int i=0;i<r.Length;i++){
        if(used[r[i]] || touches[r[i]]!=(i==0?0:1)){valid=false;break;}Put(r[i],true);
      }
      if(valid){++pivots;return r;}
    }
    return q;
 }
 static ulong Signature(int[] q){
    ulong a=0,b=0;
    for(int j=1;j<q.Length;j++){a=unchecked(a*1000003UL+(ulong)(q[j-1]^q[j]));b=unchecked(b*1000003UL+(ulong)(q[q.Length-j]^q[q.Length-j-1]));}
    return Math.Min(a,b);
 }
 static List<int[]> pool=new List<int[]>();static HashSet<ulong> known=new HashSet<ulong>();
 static void Keep(int[] q,int best){
    if(q.Length<best-13 || !known.Add(Signature(q)))return;
    pool.Add(q);
    if(pool.Count>64){pool.Sort((a,b)=>b.Length.CompareTo(a.Length));int cut=8+rnd.Next(pool.Count-8);pool.RemoveAt(cut);}
 }
 public static void Main(string[] args){
   for(int x=1;x<256;x++)bytePop[x]=bytePop[x/2]+x%2;
   for(int x=0;x<512;x++){ball[x,x>>6]|=1UL<<(x&63);neiList[x]=new int[9];for(int a=0;a<9;a++){int v=x^(1<<a);nei[x,a]=neiList[x][a]=v;ball[x,v>>6]|=1UL<<(v&63);}}
   var seeds=File.ReadAllLines(args[0]).Select(t=>Array.ConvertAll(t.Split(','),int.Parse)).ToArray();
   int rounds=int.Parse(args[2]),width=int.Parse(args[3]);rnd=new Random(int.Parse(args[4]));
   for(int k=0;k<512;k++){for(int a=0;a<9;a++)moveOrder[k,a]=a;for(int j=8;j>0;j--){int i=rnd.Next(j+1),m=moveOrder[k,j];moveOrder[k,j]=moveOrder[k,i];moveOrder[k,i]=m;}}
   var champ=seeds.OrderByDescending(x=>x.Length).First();int best=champ.Length;
   foreach(var q in seeds)Keep(q,best);
   using(var wr=new StreamWriter(args[1])){
     wr.WriteLine("-1 "+String.Join(",",champ));wr.Flush();
     for(int t=0;t<rounds && best<193;t++){
       int[] q=(int[])(t%13==12?seeds[rnd.Next(seeds.Length)]:t%7==0?champ:pool[rnd.Next(pool.Count)]).Clone();
       if(rnd.Next(2)==0)Array.Reverse(q);
       int mode=rnd.Next(8);
       if(mode<=3){
         for(int j=0;j<4;j++)q=Reroute(q,rnd.Next(3)==0);
       }else if(mode<=5)q=Pivot(q);
       else{
         int bound=q.Length-1-Array.FindLastIndex(q,z=>z<32);
         if(bound>0)Array.Resize(ref q,q.Length-rnd.Next(1,Math.Min(bound,mode==6?36:85)+1));
       }
       for(int side=0;side<2;side++){q=Beam(q,width,8+rnd.Next(65));Array.Reverse(q);if(q.Length>=193)break;}
       if(q.Length>best){
         best=q.Length;champ=q;wr.WriteLine(t+" "+String.Join(",",q));wr.Flush();
       }
       Keep(q,best);
     }
     wr.WriteLine("STATS bridge_trials="+bridgeTrials+" successful_bridges="+bridgeHits+" pivots="+pivots+" distinct="+known.Count);
   }
 }
}
