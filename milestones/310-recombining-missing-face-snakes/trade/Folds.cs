using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
class Folds {
    class Walk {
        public int[] q,at,eq,rank; public int a,b;
        public Walk(string data) {
            q=Array.ConvertAll(data.Split(','),int.Parse);at=Enumerable.Repeat(-1,512).ToArray();
            for(int i=0;i<q.Length;i++)at[q[i]]=i;
            int found=0;
            for(int i=0;i<q.Length;i++)for(int j=i+2;j<q.Length;j++)if(bits[q[i]^q[j]]==1){a=i;b=j;found++;}
            if(found!=1)throw new Exception("Expected exactly one chord");eq=new int[q.Length+1];rank=new int[q.Length+1];
        }
        int Find(int x){while(eq[x]!=x){eq[x]=eq[eq[x]];x=eq[x];}return x;}
        void Join(int x,int y){x=Find(x);y=Find(y);if(x==y)return;if(rank[x]<rank[y]){int z=x;x=y;y=z;}
          eq[y]=x;if(rank[x]==rank[y])rank[x]++;}
        public bool Visit(int[] map,int shift,bool face,out int[] result){
            result=null;int n=q.Length, ga=map[q[a]]^shift;
            if(bits[ga^q[b]]<=1)return false;
            // Consecutive positions must switch together whenever the mixed pair ceases to be an edge.
            int begin=a;
            while(begin<b && bits[(map[q[begin]]^shift)^q[begin+1]]!=1)begin++;
            if(begin==b)return false;
            int groups=0;
            for(int i=0;i<=n;i++){eq[i]=i;rank[i]=0;}
            for(int i=1;i<n;i++) {
                if(bits[(map[q[i-1]]^shift)^q[i]]!=1)eq[i]=eq[i-1];else groups++;
            }
            // Both original sites and images at or below 31 have a fixed incidence with the labelled face.
            if(face) {
                for(int i=0;i<n;i++){
                    int x=q[i],y=map[x]^shift;
                    if(y!=x && (x<32||y<32))Join(i,n);
                }
                if(Find(a)==Find(b))return false;
            }
            reached++;
            for(int i=0;i<n;i++){
                int y=map[q[i]]^shift;
                for(int k=0;k<=9;k++){
                    int j=at[y^(k==9?0:1<<k)];
                    if(j<=i || j==i+1 || (i==a && j==b))continue;
                    Join(i,j);
                }
                if(Find(a)==Find(b))return false;
            }
            int comp=Find(a);if(face && Find(n)==comp)comp=Find(b);
            result=new int[n];for(int i=0;i<n;i++)result[i]=Find(i)==comp?map[q[i]]^shift:q[i];
            return true;
        }
    }
    static int[] bits=new int[512],perm=new int[9];
    static Walk[] bank; static StreamWriter output;
    static long charts,reached,solutions,maps;
    static int minK,maxK,lo,hi;
    static bool face;
    static bool done;
    static void Process(int pairs){
        if(pairs<minK||pairs>maxK)return;
        var table=new int[512];for(int x=1;x<512;x++){int y=x&(x-1),v=x^y;table[x]=table[y]|(1<<perm[Array.IndexOf(powers,v)]);}
        for(int shift=0;shift<512 && !done;shift++){
            if((bits[shift]&1)!=0||table[shift]!=shift)continue;
            // Translation of weight greater than two makes every mixed chronological edge impossible.
            if(pairs==0 && bits[shift]!=2)continue;
            long m=maps++;if(m<lo||m>=hi)continue;
            for(int j=0;j<bank.Length;j++){
                int[] res;charts++;if(!bank[j].Visit(table,shift,face,out res))continue;
                solutions++;output.WriteLine(j+" "+string.Join(",",perm)+" "+shift+" "+string.Join(",",res));output.Flush();
                if(solutions==24){done=true;break;}
            }
        }
    }
    static int[] powers=Enumerable.Range(0,9).Select(i=>1<<i).ToArray();
    static void Generate(int at,int pairs){
        if(done)return;while(at<9&&perm[at]>=0)at++;if(at==9){Process(pairs);return;}
        perm[at]=at;Generate(at+1,pairs);perm[at]=-1;
        if(pairs>=maxK)return;
        for(int j=at+1;j<9;j++)if(perm[j]<0){perm[at]=j;perm[j]=at;Generate(at+1,pairs+1);perm[at]=perm[j]=-1;}
    }
    public static void Main(string[] args){
        for(int x=1;x<512;x++)bits[x]=1+bits[x&(x-1)];for(int k=0;k<9;k++)perm[k]=-1;
        bank=File.ReadAllLines(args[0]).Select(s=>new Walk(s)).ToArray();minK=int.Parse(args[2]);maxK=int.Parse(args[3]);lo=int.Parse(args[4]);hi=int.Parse(args[5]);face=args[6]=="face";
        using(output=new StreamWriter(args[1])){Generate(0,0);output.WriteLine("TOTAL "+maps+" "+charts+" "+reached+" "+solutions);}
    }
}
