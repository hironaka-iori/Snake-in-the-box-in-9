using System;
using System.IO;
using System.Linq;

// Fixed-length verification independent of the longest-run scanner. A moving
// window maintains the numbers of requirements for and against each face site.
class Boundary {
    static int n,size,d,stamp;static uint[] orbit;static int[][] members;
    static int[] on=new int[512],seen=new int[512],degree=new int[512],sites=new int[224],face=new int[32],label=new int[512],layer=new int[512];
    static uint[] yes=new uint[193],no=new uint[193];static int[] need=new int[32],avoid=new int[32];static uint must,ban;
    static ulong[][] pos=new ulong[1024][],neg=new ulong[1024][];
    static long windows,conflicts,trials,accepted;static StreamWriter hits;static int donor;
    static int Low(uint b){
        int k=0;if((b&65535)==0){b>>=16;k=16;}if((b&255)==0){b>>=8;k+=8;}if((b&15)==0){b>>=4;k+=4;}
        if((b&3)==0){b>>=2;k+=2;}return k+((b&1)==0?1:0);
    }
    static int MinBit(ulong b){return (uint)b==0?32+Low((uint)(b>>32)):Low((uint)b);}
    static void Counts(uint bits,int[] count,ref uint field,int delta){
        while(bits!=0){uint b=bits&(~bits+1);bits^=b;int j=Low(b);count[j]+=delta;
            if(count[j]==0)field&=~b;else field|=b;}
    }
    static bool Valid(int[] q,int l,int ix){
        ++stamp;int c=0;
        foreach(int a in members[ix]){int v=face[a];on[v]=stamp;sites[c++]=v;}
        for(int j=l;j<=l+d;j++){
            int v=q[j];if(on[v]==stamp)continue;
            if(layer[v]==0)return false;
            on[v]=stamp;sites[c++]=v;
        }
        for(int j=0;j<c;j++){
            int v=sites[j],dg=0;for(int a=0;a<n;a++)if(on[v^(1<<a)]==stamp)dg++;
            if(dg>2)return false;degree[v]=dg;
        }
        int total=0;
        for(int j=0;j<c;j++){
            int v=sites[j];if(degree[v]>1 || seen[v]==stamp)continue;
            int prev=-1;
            while(v>=0){
                seen[v]=stamp;total++;int next=-1;
                for(int a=0;a<n;a++){int u=v^(1<<a);if(u!=prev && on[u]==stamp){next=u;break;}}
                prev=v;v=next;
            }
        }
        return total==c;
    }
    static void Audit(int[] q,int axes,int f){
        for(int v=0;v<size;v++){
            int delta=(v^f)&~axes;
            layer[v]=delta==0?0:(delta&(delta-1))==0?1:2;
            if(delta==0)face[label[v]]=v;
        }
        for(int j=0;j<q.Length;j++){
            int v=q[j],s=label[v];yes[j]=no[j]=0;
            if(layer[v]>1)continue;
            int prev=j>0?q[j-1]:-1,next=j+1<q.Length?q[j+1]:-1;
            if(layer[v]==0){
                yes[j]=1U<<s;
                for(int a=0;a<5;a++){
                    int t=s^(1<<a);if(face[t]!=prev && face[t]!=next)no[j]|=1U<<t;
                }
            }else if(face[s]!=prev && face[s]!=next)no[j]=1U<<s;
        }
        must=ban=0;Array.Clear(need,0,32);Array.Clear(avoid,0,32);
        for(int j=0;j<=d;j++)Counts(yes[j],need,ref must,1);
        for(int j=1;j<d;j++)Counts(no[j],avoid,ref ban,1);
        for(int l=0;l+d<q.Length;l++){
            windows++;
            if((must&ban)!=0)conflicts++;
            else{
                int py0=(int)(must&255),py1=256+(int)((must>>8)&255),py2=512+(int)((must>>16)&255),py3=768+(int)(must>>24);
                int pn0=(int)(ban&255),pn1=256+(int)((ban>>8)&255),pn2=512+(int)((ban>>16)&255),pn3=768+(int)(ban>>24);
                for(int b=0;b<15;b++){
                    ulong choices=pos[py0][b]&pos[py1][b]&pos[py2][b]&pos[py3][b]&neg[pn0][b]&neg[pn1][b]&neg[pn2][b]&neg[pn3][b];
                    while(choices!=0){
                        int ix=64*b+MinBit(choices);choices&=choices-1;trials++;
                        if(Valid(q,l,ix)){accepted++;hits.WriteLine(donor+" "+l+" "+axes+" "+f+" "+orbit[ix]);}
                    }
                }
            }
            if(l+d+1<q.Length){
                Counts(yes[l],need,ref must,-1);Counts(yes[l+d+1],need,ref must,1);
                Counts(no[l+1],avoid,ref ban,-1);Counts(no[l+d],avoid,ref ban,1);
            }
        }
    }
    static void Main(string[] args){
        n=int.Parse(args[2]);size=1<<n;d=int.Parse(args[3]);
        orbit=File.ReadAllLines(args[1]).Select(uint.Parse).ToArray();
        members=orbit.Select(x=>Enumerable.Range(0,32).Where(i=>(x&(1U<<i))!=0).ToArray()).ToArray();
        for(int g=0;g<4;g++)for(int v=0;v<256;v++){
            int a=256*g+v;pos[a]=new ulong[15];neg[a]=new ulong[15];
            uint pattern=(uint)v<<(8*g);
            for(int j=0;j<orbit.Length;j++){
                if((orbit[j]&pattern)==pattern)pos[a][j/64]|=1UL<<j;
                if((orbit[j]&pattern)==0)neg[a][j/64]|=1UL<<j;
            }
        }
        using(hits=new StreamWriter(args[5]))foreach(string row in File.ReadAllLines(args[0])){
            int[] q=Array.ConvertAll(row.Split(','),int.Parse);
            for(int axes=0;axes<size;axes++){
                var bits=Enumerable.Range(0,n).Where(a=>(axes&(1<<a))!=0).ToArray();if(bits.Length!=5)continue;
                for(int v=0;v<size;v++){int s=0;for(int a=0;a<5;a++)s|=((v>>bits[a])&1)<<a;label[v]=s;}
                for(int f=0;f<size;f++)if((f&axes)==0)Audit(q,axes,f);
            }
            donor++;
        }
        File.WriteAllText(args[4],String.Join(" ",new long[]{windows,conflicts,trials,accepted}));
    }
}
