using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

class Rare {
    static int[] pop=new int[512],lo=new int[512],hi=new int[512];
    static int[] sites=new int[512],bits=new int[512],q;
    static int[,] prefix=new int[193,16],suffix=new int[193,16];
    static HashSet<int> orbit;
    static HashSet<string> seen=new HashSet<string>();
    static int mask,source,n=9,length,best=0;
    static StreamWriter output;
    static long candidates;
    static void Try(int i,int j,int a,int b){
        if(j<=i || i< -1 || j>length)return;
        int edges=i+length-j+(b<0?1:2);
        if(edges<95)return;
        int sa=sites[a],ca=prefix[i+1,sa]|suffix[j,sa]|bits[a];
        bool hit;
        if(b<0)hit=orbit.Contains(ca);
        else if(sites[b]==sa)hit=orbit.Contains(ca|bits[b]);
        else hit=orbit.Contains(ca)||orbit.Contains(prefix[i+1,sites[b]]|suffix[j,sites[b]]|bits[b]);
        if(!hit)return;
        ++candidates;
        if(edges<Math.Max(128,best-9) && edges<=best)return;
        string k=source+","+i+","+j+","+a+","+b;
        if(!seen.Add(k))return;
        best=Math.Max(best,edges);
        output.WriteLine(source+" "+mask+" "+i+" "+j+" "+a+" "+b+" "+edges);
    }
    static void Scan(){
        for(int x=0;x<512;x++){
            if(lo[x]>=length)continue;
            if(lo[x]<hi[x])Try(lo[x],hi[x],x,-1);
            Try(lo[x],length,x,-1);Try(-1,hi[x],x,-1);
            for(int axis=0;axis<n;axis++){
                int z=x^(1<<axis);
                if(lo[z]>=length)continue;
                if(hi[x]<hi[z] && lo[x]<lo[z])Try(lo[x],hi[z],x,z);
                if(lo[x]<lo[z])Try(lo[x],length,x,z);
                if(hi[x]<hi[z])Try(-1,hi[z],x,z);
            }
        }
    }
    public static void Main(string[] args){
        orbit=new HashSet<int>(File.ReadAllLines(args[0]).Select(x=>unchecked((int)uint.Parse(x))));
        var bank=File.ReadAllLines(args[1]);using(output=new StreamWriter(args[2])){
        for(int i=1;i<512;i++)pop[i]=pop[i/2]+i%2;
        for(source=0;source<bank.Length;source++){
          q=Array.ConvertAll(bank[source].Split(','),int.Parse);length=q.Length;
          for(int x=0;x<512;x++){lo[x]=length;hi[x]=-1;}
          for(int j=0;j<length;j++)for(int a=0;a<n;a++){
            int x=q[j]^(1<<a);lo[x]=Math.Min(lo[x],j);hi[x]=j;
          }
          foreach(int v in q)lo[v]=length;
          for(mask=0;mask<512;mask++)if(pop[mask]==5){
            for(int x=0;x<512;x++){int low=0,high=0,k=0,h=0;
                for(int a=0;a<n;a++)if((mask&(1<<a))!=0)low|=((x>>a)&1)<<k++;else high|=((x>>a)&1)<<h++;
                sites[x]=high;bits[x]=1<<low;}
            for(int a=0;a<16;a++){prefix[0,a]=0;suffix[length,a]=0;}
            for(int j=0;j<length;j++)for(int a=0;a<16;a++){
                prefix[j+1,a]=prefix[j,a]|(sites[q[j]]==a?bits[q[j]]:0);
                int k=length-1-j;suffix[k,a]=suffix[k+1,a]|(sites[q[k]]==a?bits[q[k]]:0);
            }
            Scan();
          }
        }
        output.WriteLine("TOTAL "+candidates+" "+best);}
    }
}
