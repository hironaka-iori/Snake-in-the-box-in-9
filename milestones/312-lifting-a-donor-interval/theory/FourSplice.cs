using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

partial class Lifts {
    static long placements4,seams4,choices4,hits4;
    static StreamWriter output4;
    static void FourSplices(int[] walk) {
        int length=walk.Length,lower=1,upper=length-2;
        int[] earliest=Enumerable.Repeat(length,1<<dim).ToArray();
        int[] latest=Enumerable.Repeat(-1,1<<dim).ToArray();
        // When the corner is removed, every old bad pair must span its index.
        // A connected walk always meets its predecessor, which is not a defect.
        for(int j=0;j<length;j++){
            if(j>=2){
                int old=walk[j-2];
                for(int b=-1;b<dim;b++){
                    int v=old^(b<0?0:1<<b);
                    latest[v]=j-2;
                }
                if(latest[walk[j]]>=0){
                    lower=Math.Max(lower,latest[walk[j]]);upper=Math.Min(upper,j);
                    if(lower>upper)return;
                }
            }
        }
        for(int v=0;v<latest.Length;v++)latest[v]=-1;
        for(int j=0;j<length;j++)for(int b=-1;b<dim;b++){
            int v=walk[j]^(b<0?0:1<<b);
            earliest[v]=Math.Min(earliest[v],j);latest[v]=j;
        }
        for(int k=lower;k<=upper;k++){
            int oldAxes=walk[k-1]^walk[k+1];
            if(weights[oldAxes]!=2)continue;
            for(int a=0;a<dim;a++)if((oldAxes&(1<<a))==0)
            for(int b=a+1;b<dim;b++)if((oldAxes&(1<<b))==0){
                int other=(1<<a)|(1<<b),h=other|oldAxes;
                bool clear=true;
                // A mixed pair is always nonconsecutive as the cut lies between it.
                if(k<=length-1-k){
                    for(int i=0;i<k && clear;i++)clear=latest[walk[i]^h]<=k;
                }else{
                    for(int j=k+1;j<length && clear;j++)clear=earliest[walk[j]^h]>=k;
                }
                if(!clear)continue;
                seams4++;
                for(int bits=other;bits!=0;bits&=bits-1){
                    int v=walk[k-1]^(bits&-bits);choices4++;
                    bool good=true;
                    for(int i=0;i<length&&good;i++)if(i!=k){
                        int d=weights[v^walk[i]^(i<k?0:h)];
                        good=Math.Abs(i-k)==1?d==1:d>1;
                    }
                    if(!good)continue;
                    hits4++;
                    int[] result=(int[])walk.Clone();result[k]=v;
                    for(int j=k+1;j<length;j++)result[j]^=h;
                    output4.WriteLine(qid+" "+bit+" "+lo+" "+hi+" "+h+" "+k+" "+String.Join(",",result));
                }
            }
        }
    }
    public static void FourMain(string[] args) {
        dim=int.Parse(args[1]);threshold=int.Parse(args[4]);
        minimum=threshold;excludeStars=threshold>=0;
        for(int i=1;i<512;i++)weights[i]=weights[i>>1]+(i&1);
        using(output4=new StreamWriter(args[2]))using(var counts=new StreamWriter(args[3])) {
            foreach(string line in File.ReadLines(args[0])) {
                q=Array.ConvertAll(line.Split(','),int.Parse);n=q.Length;stride=n+1;
                for(int t=0;t<5;t++)ps[t]=new int[stride*stride];
                for(int v=0;v<512;v++)index[v]=-1;
                for(int i=0;i<n;i++)index[q[i]]=i;
                placements4=seams4=choices4=hits4=0;
                for(int e=0;e<dim;e++){
                    bit=1<<e;Tables();
                    for(lo=0;lo<n;lo++)for(hi=lo;hi<n;hi++)if(Wanted()){
                        placements4++;FourSplices(Make());
                    }
                }
                counts.WriteLine(qid+" "+placements4+" "+seams4+" "+choices4+" "+hits4);
                qid++;
            }
        }
    }
}
class FourRoot {public static void Main(string[] args){Lifts.FourMain(args);}}
