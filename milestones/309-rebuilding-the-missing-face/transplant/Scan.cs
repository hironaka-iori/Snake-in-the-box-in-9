using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

class Scan {
    struct Bits {
        public ulong x,y,z;
        public void Set(int i){if(i<64)x|=1UL<<i;else if(i<128)y|=1UL<<i;else z|=1UL<<i;}
        public static Bits operator |(Bits a,Bits b){return new Bits{x=a.x|b.x,y=a.y|b.y,z=a.z|b.z};}
    }
    static int n,size,source,min,best,cap;static int[] q,pos,layer,freeSite,pop=new int[512],face=new int[32],site=new int[512],orbitOffsets;
    static uint[] masks;static int[][] orbitFaces;
    static Bits[] plus=new Bits[32],minus=new Bits[32],table=new Bits[1024];static ulong[] bad=new ulong[3];
    static int[] stamp=new int[512],degree=new int[512],seen=new int[512],queue=new int[512],vs=new int[224];
    static int epoch,faceAxes,faceBase;static long charts,accepted,intervals;
    static StreamWriter results,summary;
    static int[] trace=new int[32];static HashSet<string> stored=new HashSet<string>();
    static int[] bestByComponents=new int[6],savedByComponents=new int[6];
    static int Low(ulong x){
        int k=0;if((uint)x==0){x>>=32;k=32;}if((x&65535)==0){x>>=16;k+=16;}
        if((x&255)==0){x>>=8;k+=8;}if((x&15)==0){x>>=4;k+=4;}if((x&3)==0){x>>=2;k+=2;}
        return k+((x&1)==0?1:0);
    }
    static int High(ulong x){
        int k=0;if(x>>32!=0){x>>=32;k=32;}if(x>>16!=0){x>>=16;k+=16;}
        if(x>>8!=0){x>>=8;k+=8;}if(x>>4!=0){x>>=4;k+=4;}if(x>>2!=0){x>>=2;k+=2;}
        return k+(x>>1!=0?1:0);
    }
    static bool Union(int l,int r,int mask){
        intervals++;epoch++;int count=0;
        for(int j=l;j<=r;j++){
            int v=q[j];
            if(layer[v]==0 && (masks[mask]&(1U<<freeSite[v]))==0)return false;
            vs[count++]=v;stamp[v]=epoch;
        }
        foreach(int i in orbitFaces[mask]){
            int v=face[i];if(stamp[v]!=epoch){vs[count++]=v;stamp[v]=epoch;}
        }
        for(int j=0;j<count;j++){
            int v=vs[j],d=0;
            for(int a=0;a<n;a++)if(stamp[v^(1<<a)]==epoch && ++d>2)return false;
            degree[v]=d;
        }
        int visited=0,components=0;
        for(int i=0;i<count;i++){
            int v=vs[i];if(degree[v]>1 || seen[v]==epoch)continue;
            components++;int prev=-1;
            while(v>=0){seen[v]=epoch;visited++;int next=-1;
                for(int a=0;a<n;a++){int u=v^(1<<a);if(u!=prev && stamp[u]==epoch){next=u;break;}}
                prev=v;v=next;
            }
        }
        if(visited!=count)return false;
        accepted++;int len=r-l;best=Math.Max(best,len);
        // Among near-longest runs collect separate ledgers for component counts.
        if(len>=bestByComponents[components]){
            if(len>bestByComponents[components]){bestByComponents[components]=len;savedByComponents[components]=0;}
            if(savedByComponents[components]<cap){
                string k=String.Join(",",new int[]{l,r,faceAxes,faceBase,mask});
                if(stored.Add(k)){
                    results.WriteLine(String.Join(" ",new int[]{source,l,r,faceAxes,faceBase,mask,components,count}));
                    savedByComponents[components]++;
                }
            }
        }
        return true;
    }
    static void Range(int from,int through,int mask){
        int lo=Math.Max(0,from-1),hi=Math.Min(q.Length-1,through+1);
        for(int l=lo;l+Math.Max(best,min)<=hi;l++)
            for(int r=hi;r>=l+Math.Max(best,min);r--)
                if(Union(l,r,mask))break;
    }
    static void Runs(int mask){
        int threshold=Math.Max(best,min);
        if(threshold>=66){
            int last=-1;
            for(int j=1;j<=2 && j*64<q.Length;j++){
                int prev=j-1,next=j;
                while(prev>=0 && bad[prev]==0)prev--;
                while(next<3 && bad[next]==0)next++;
                int lo=prev<0?0:64*prev+High(bad[prev])+1;
                int hi=next==3?q.Length-1:Math.Min(q.Length-1,64*next+Low(bad[next])-1);
                if(lo!=last && hi-lo+2>=threshold)Range(lo,hi,mask);
                last=lo;
            }
            return;
        }
        int start=0;
        for(int j=0;j<3;j++){
            ulong w=bad[j];while(w!=0){int v=64*j+Low(w);w&=w-1;
                if(v-start+1>=threshold)Range(start,v-1,mask);start=v+1;
            }
        }
        if(q.Length-start+1>=threshold)Range(start,q.Length-1,mask);
    }
    static void Face(int axes,int outside){
        faceAxes=axes;faceBase=outside;
        Array.Clear(plus,0,32);Array.Clear(minus,0,32);
        for(int v=0;v<size;v++)layer[v]=pop[(v^outside)&~axes];
        for(int k=0;k<32;k++)face[k]=outside|trace[k];
        for(int j=0;j<q.Length;j++){
            int v=q[j],s=freeSite[v],prev=j==0?-1:q[j-1],next=j+1==q.Length?-1:q[j+1];
            if(layer[v]==0){
                plus[s].Set(j);
                for(int a=0;a<5;a++){int t=s^(1<<a);if(face[t]!=prev && face[t]!=next)minus[t].Set(j);}
            }else if(layer[v]==1 && face[s]!=prev && face[s]!=next)minus[s].Set(j);
        }
        for(int group=0;group<4;group++){
            int off=group*256;table[off]=new Bits();
            for(int bit=0;bit<8;bit++){
                int a=group*8+bit,sz=1<<bit;
                for(int m=0;m<sz;m++){
                    Bits p=table[off+m];table[off+m+sz]=p|minus[a];table[off+m]=p|plus[a];
                }
            }
        }
        for(int k=0;k<masks.Length;k++){
            int i=k*4;Bits b=table[orbitOffsets[i]]|table[orbitOffsets[i+1]]|table[orbitOffsets[i+2]]|table[orbitOffsets[i+3]];
            bad[0]=b.x;bad[1]=b.y;bad[2]=b.z;Runs(k);
        }
        charts+=masks.Length;
    }
    static void Main(string[] args){
        n=int.Parse(args[2]);size=1<<n;min=int.Parse(args[3]);cap=int.Parse(args[4]);
        masks=File.ReadAllLines(args[1]).Select(uint.Parse).ToArray();
        orbitFaces=masks.Select(m=>Enumerable.Range(0,32).Where(j=>(m&(1U<<j))!=0).ToArray()).ToArray();
        orbitOffsets=new int[4*masks.Length];
        for(int i=0;i<masks.Length;i++)for(int g=0;g<4;g++)orbitOffsets[4*i+g]=256*g+(int)((masks[i]>>(8*g))&255);
        pos=new int[size];layer=new int[size];freeSite=new int[size];
        for(int v=1;v<size;v++)pop[v]=pop[v>>1]+(v&1);
        using(results=new StreamWriter(args[5]))using(summary=new StreamWriter(args[6])){
            source=0;
            foreach(string row in File.ReadAllLines(args[0])){
                q=Array.ConvertAll(row.Split(','),int.Parse);best=min-1;charts=accepted=intervals=0;
                Array.Clear(bestByComponents,0,6);Array.Clear(savedByComponents,0,6);stored.Clear();
                for(int axes=0;axes<size;axes++)if(pop[axes]==5){
                    int[] ab=Enumerable.Range(0,n).Where(j=>(axes&(1<<j))!=0).ToArray();
                    for(int i=0;i<32;i++){int t=0;for(int a=0;a<5;a++)if((i&(1<<a))!=0)t|=1<<ab[a];trace[i]=t;}
                    for(int v=0;v<size;v++){int s=0;for(int a=0;a<5;a++)if((v&(1<<ab[a]))!=0)s|=1<<a;freeSite[v]=s;}
                    for(int f=0;f<size;f++)if((f&axes)==0)Face(axes,f);
                }
                summary.WriteLine(String.Join(" ",new long[]{source,best,charts,intervals,accepted}));summary.Flush();
                if(source%10==0)Console.WriteLine(source+" "+best+" "+intervals+" "+accepted);
                source++;
            }
        }
    }
}
