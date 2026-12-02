using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

class Inverse {
    static int[] target,walk,donor,seen=new int[512],index=new int[512];
    static int n,dim,src,stamp;static long variants,candidates,viable,valid,interior;
    static int[][] table=new int[512][];static StreamWriter wins;
    static void Tables(){
        int stride=n+1;
        for(int v=0;v<index.Length;v++)index[v]=-1;for(int k=0;k<n;k++)index[target[k]]=k;
        for(int a=0;a<dim;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++){
            int mask=(1<<a)^(1<<b)^(1<<c);var p=new int[stride*stride];table[mask]=p;
            for(int k=0;k<n;k++){
                int v=target[k]^mask,here=(k+1)*stride;
                for(int z=-1;z<dim;z++){int h=index[z<0?v:v^(1<<z)];if(h>=0)p[here+h+1]=1;}
                int count=0;for(int j=1;j<=n;j++){count+=p[here+j];p[here+j]=count+p[here-stride+j];}
            }
        }
    }
    static int Delta(int mask,int value,int x,int y,bool outer){
        int total=0,v=value^mask;
        for(int a=-1;a<dim;a++){int t=index[a<0?v:v^(1<<a)];if(t>=0&&(outer?(t<x||t>y):(t>=x&&t<=y)))total++;}
        return total;
    }
    static bool Literal(int i,int t,int mask){
        stamp++;int end=t-3;
        for(int k=0;k<donor.Length;k++){
            int v=k<i?walk[k]:(k<=end?walk[k+3]^mask:walk[k+6]);
            if(seen[v]==stamp)return false;
            int contacts=0;for(int a=0;a<dim;a++)if(seen[v^(1<<a)]==stamp&&++contacts>1)return false;
            if(contacts!=(k>0?1:0))return false;
            donor[k]=v;seen[v]=stamp;
        }return true;
    }
    static void Pair(int i,int t,int mask,int s,int value){
        candidates++;
        int x=i+3,y=t,stride=n+1,a=x*stride,b=(y+1)*stride;
        int[] p=table[mask];int beyond=Math.Min(n,t+4);
        int contacts=p[b+i]-p[a+i]+p[b+n]-p[a+n]-p[b+beyond]+p[a+beyond];
        if(s>=0){
            if(s>=x&&s<=y)contacts+=Delta(mask,value,i,t+3,true)-Delta(mask,target[s],i,t+3,true);
            if(s<i||s>t+3)contacts+=Delta(mask,value,x,y,false)-Delta(mask,target[s],x,y,false);
        }
        // Only the two actual adjacencies across the splice boundaries remain.
        if(contacts!=(i>0?1:0)+(beyond<n?1:0))return;
        viable++;if(!Literal(i,t,mask))return;
        valid++;if(i>0&&beyond<n)interior++;
        wins.WriteLine(src+" "+s+" "+value+" "+i+" "+t+" "+mask+" "+String.Join(",",donor));
    }
    static void Variant(int s,int value){
        variants++;if(s>=0)walk[s]=value;
        var prior=new List<int>[512];
        for(int t=0;t+3<n;t++){
            int m=walk[t]^walk[t+3];
            int a=walk[t]^walk[t+1],b=walk[t+1]^walk[t+2],c=walk[t+2]^walk[t+3];
            if(a==b||b==c||a==c)continue;
            if(prior[m]==null)prior[m]=new List<int>();
            foreach(int i in prior[m]){if(i+3>t)break;Pair(i,t,m,s,value);}
            prior[m].Add(t);
        }
        if(s>=0)walk[s]=target[s];
    }
    static void Main(string[] args){
        dim=int.Parse(args[1]);
        using(wins=new StreamWriter(args[2]))using(var summary=new StreamWriter(args[3])){
            foreach(string line in File.ReadLines(args[0])){
                target=Array.ConvertAll(line.Split(','),int.Parse);walk=(int[])target.Clone();n=target.Length;donor=new int[n-6];
                variants=candidates=viable=valid=interior=0;Tables();Variant(-1,-1);
                for(int s=0;s<n;s++){
                    if(s>0&&s+1<n){Variant(s,target[s-1]^target[s]^target[s+1]);continue;}
                    int v=target[s==0?1:n-2];for(int a=0;a<dim;a++)if((v^(1<<a))!=target[s])Variant(s,v^(1<<a));
                }
                summary.WriteLine(String.Join(" ",new long[]{src,variants,candidates,viable,valid,interior}));summary.Flush();src++;
            }
        }
    }
}
