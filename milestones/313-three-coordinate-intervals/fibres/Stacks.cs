using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

class Stacks {
    static ulong[] masks;
    static int[][] neighbours,positive,component,sizes;
    static int[] axes,roots,support,at=new int[8],parent=new int[8],order=new int[6],queue=new int[8];
    static int[,] baseEdges;static int edgeCount;
    static long total,active,large;static int best;static string example;
    static bool[] seen=new bool[8];static int[] union=new int[192],weight=new int[192],offset=new int[8];
    static int Low(ulong x){int n=0;if((x&0xffffffffUL)==0){x>>=32;n+=32;}if((x&65535)==0){x>>=16;n+=16;}
        if((x&255)==0){x>>=8;n+=8;}if((x&15)==0){x>>=4;n+=4;}if((x&3)==0){x>>=2;n+=2;}if((x&1)==0)n++;return n;}
    static int Root(int x){while(union[x]!=x){union[x]=union[union[x]];x=union[x];}return x;}
    static void Components(int k){
        int[] ids=Enumerable.Repeat(-1,64).ToArray(),q=new int[64];var counts=new List<int>();ulong m=masks[k];int used=0;
        for(int v=0;v<64;v++)if(((m>>v)&1)!=0&&ids[v]<0){
            int lo=0,hi=0;q[hi++]=v;ids[v]=counts.Count;
            while(lo<hi){int x=q[lo++];for(int a=0;a<6;a++){int y=x^(1<<a);if(((m>>y)&1)==0)continue;used|=1<<a;
                if(ids[y]<0){ids[y]=counts.Count;q[hi++]=y;}}}
            counts.Add(hi);
        }axes[k]=used;component[k]=ids;sizes[k]=counts.ToArray();
    }
    static int Largest(){
        int count=0,result=1;
        foreach(int s in support){offset[s]=count;foreach(int w in sizes[at[s]]){union[count]=count;weight[count++]=w;result=Math.Max(result,w);}}
        for(int k=0;k<edgeCount;k++){
            int s=baseEdges[k,0],t=baseEdges[k,1],a=at[s],b=at[t];ulong cross=masks[a]&masks[b];
            while(cross!=0){
                int v=Low(cross);cross&=cross-1;
                int i=Root(offset[s]+component[a][v]),j=Root(offset[t]+component[b][v]);
                if(i==j)continue;union[j]=i;weight[i]+=weight[j];result=Math.Max(result,weight[i]);
            }
        }return result;
    }
    static bool CanonicalTree(){
        Array.Clear(seen,0,8);int lo=0,hi=0;int r=support[0];seen[r]=true;queue[hi++]=r;
        while(lo<hi){int v=queue[lo++];foreach(int w in support){
            if(seen[w]||!Unit(v^w)||(masks[at[v]]&masks[at[w]])==0)continue;
            if(parent[w]!=v)return false;seen[w]=true;queue[hi++]=w;
        }}return hi==6;
    }
    static bool Unit(int x){return x!=0&&(x&(x-1))==0;}
    static void Search(int pos,int ax){
        if(pos==6){
            if(!CanonicalTree())return;
            total++;if(ax!=63)return;active++;
            int top=Largest();if(top>best){best=top;example=String.Join(",",support.Select(s=>masks[at[s]]));}
            if(top>=190)large++;return;
        }
        int v=order[pos],f=at[parent[v]];
        foreach(int x in positive[f]){
            bool ok=true;
            for(int j=0;j<pos&&ok;j++){int s=order[j];if(s!=parent[v]&&Unit(v^s))
                ok=Array.BinarySearch(neighbours[at[s]],x)>=0;}
            if(!ok)continue;at[v]=x;Search(pos+1,ax|axes[x]);
        }
    }
    static void Tree(int bits){
        Array.Clear(seen,0,8);int lo=0,hi=0,r=support[0];order[hi++]=r;seen[r]=true;
        while(lo<hi){int v=order[lo++];for(int k=0;k<edgeCount;k++)if((bits&(1<<k))!=0){
            int a=baseEdges[k,0],b=baseEdges[k,1],w=v==a?b:(v==b?a:-1);
            if(w<0||seen[w])continue;seen[w]=true;parent[w]=v;order[hi++]=w;
        }}
        if(hi!=6)return;
        foreach(int mask in roots){at[r]=mask;Search(1,axes[mask]);}
    }
    static void Main(string[] args){
        masks=File.ReadAllLines(args[0]).Select(ulong.Parse).ToArray();
        neighbours=File.ReadAllLines(args[1]).Select(r=>Array.ConvertAll(r.Split(','),int.Parse)).ToArray();
        roots=Array.ConvertAll(File.ReadAllText(args[2]).Split(','),int.Parse);
        positive=new int[masks.Length][];component=new int[masks.Length][];sizes=new int[masks.Length][];axes=new int[masks.Length];
        for(int k=0;k<masks.Length;k++){positive[k]=neighbours[k].Where(j=>(masks[k]&masks[j])!=0).ToArray();Components(k);}
        using(var output=new StreamWriter(args[3]))for(int d=1;d<=3;d++){
            int omitted=(1<<d)-1;support=Enumerable.Range(1,7).Where(x=>x!=omitted).ToArray();
            baseEdges=new int[12,2];edgeCount=0;foreach(int s in support)foreach(int t in support)
                if(t>s&&Unit(s^t)){baseEdges[edgeCount,0]=s;baseEdges[edgeCount++,1]=t;}
            total=active=large=0;best=0;example="-";
            for(int bits=0;bits<(1<<edgeCount);bits++){int n=0;for(int j=bits;j!=0;j&=j-1)n++;if(n==5)Tree(bits);}
            output.WriteLine(d+" "+total+" "+active+" "+best+" "+large+" "+Math.Max(96,best)+" "+example);output.Flush();
        }
    }
}
