using System;
using System.Linq;
using System.IO;
using System.Collections.Generic;
partial class Trade {
 public static void Main(string[] args){
   donor=Array.ConvertAll(File.ReadAllText(args[0]).Trim().Split(','),int.Parse);
   int chA=int.Parse(args[2]),chB=int.Parse(args[3]),span=int.Parse(args[4]),extra=int.Parse(args[5]),target=int.Parse(args[6]);threshold=int.Parse(args[7]);chartCap=int.Parse(args[8]);listLimit=400;best=threshold-1;
   for(int x=0;x<512;x++)for(int a=0;a<9;a++)nb[x,a]=x^(1<<a);
   // Components() assumes that, after deletion, the surviving vertex set has precisely its chronological adjacency.
   // Removing either endpoint of the sole original chord ensures this.
   foreach(int x in donor)Put(x,true);
   using(wr=new StreamWriter(args[1])){
     for(int gap=1;gap<=span && !halt;gap++)for(int i=0;i+gap<=donor.Length && !halt;i++){
       int j=i+gap-1;if(!((i<=chA && chA<=j)||(i<=chB && chB<=j)))continue;
       bool ok=true;for(int k=i;k<=j;k++)if(donor[k]<32){ok=false;break;}if(!ok)continue;
       var cut=Enumerable.Range(i,gap).ToList();
       for(int k=-1;k<donor.Length && !halt;k++){
         if(k==-1 && extra==1)continue;if(k>=0 && (extra==0 || donor[k]<32 || (i-1<=k && k<=j+1)))continue;
         int[] del=k<0?cut.ToArray():cut.Concat(new int[]{k}).OrderBy(x=>x).ToArray();
         B=target-(donor.Length-1)+del.Length;donorID=i*100000+j*200+(k+1);Components(del);
       }
     }
     wr.WriteLine("TOTAL "+charts+" "+caps+" "+states+" "+totalComplete+" "+best);
   }
 }
}
