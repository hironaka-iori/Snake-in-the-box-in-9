using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

// Retain both terminal runs in the coordinates of one donor and replace the
// interval between their tips. Distances in the frozen exterior give a bound
// on how soon a simple induced continuation can reach the second tip.
class Fixed {
    static int n,size,source,dest,length,stamp,limit,queryNodes,index,cut;
    static bool stopped,positive;
    static int[] q,weight,contacts,wave,dist,mark,route;
    static bool[] used;
    static StreamWriter output;
    static void Mark(int v,int change) {
        used[v]=change==1;
        for(int a=0;a<n;a++)contacts[v^(1<<a)]+=change;
    }
    static bool Reachable() {
        ++stamp;wave[0]=dest;mark[dest]=stamp;dist[dest]=0;
        int tail=1;bool near=false;
        for(int i=0;i<tail;i++) {
            int v=wave[i],d=dist[v];
            if(d==length-1)continue;
            if(v!=dest && weight[v^source]==1)continue;
            for(int a=0;a<n;a++) {
                int w=v^(1<<a);
                if(used[w] || mark[w]==stamp)continue;
                bool first=weight[w^source]==1, last=weight[w^dest]==1;
                if(last && d!=0)continue;
                if(contacts[w]!=(first?1:0)+(last?1:0))continue;
                if(d+1+weight[w^source]>length)continue;
                mark[w]=stamp;dist[w]=d+1;wave[tail++]=w;
                if(first)near=true;
            }
        }
        return near;
    }
    static void Grow(int v,int d) {
        if(stopped||positive)return;
        if(limit>0 && queryNodes>=limit){stopped=true;return;}
        ++queryNodes;
        if(d==length-1) {
            if(weight[v^dest]!=1)throw new Exception("Lost target");
            route[length]=dest;
            var path=q.Take(cut).Concat(route.Take(length+1)).Concat(q.Skip(cut+length-1));
            output.WriteLine("PATH "+index+" "+cut+" "+(length-2)+" "+String.Join(",",path));
            output.Flush();positive=true;return;
        }
        for(int a=0;a<n;a++) {
            int w=v^(1<<a),after=d+1,remaining=length-after;
            if(used[w] || mark[w]!=stamp || dist[w]>remaining)continue;
            bool final=remaining==1;
            if((weight[w^dest]==1)!=final || contacts[w]!=(final?2:1))continue;
            route[after]=w;Mark(w,1);Grow(w,after);Mark(w,-1);
            if(stopped||positive)return;
        }
    }
    public static void Main(string[] args) {
        n=int.Parse(args[1]);size=1<<n;int low=int.Parse(args[2]),high=int.Parse(args[3]);
        limit=int.Parse(args[4]);bool onlyGeodesic=args[5]=="geodesic";
        weight=new int[size];contacts=new int[size];wave=new int[size];dist=new int[size];mark=new int[size];
        used=new bool[size];route=new int[high+3];
        for(int v=1;v<size;v++)weight[v]=weight[v>>1]+(v&1);
        long[,] counts=new long[high+1,5];
        using(output=new StreamWriter(args[6])) {
            index=0;
            foreach(string line in File.ReadLines(args[0])) {
                q=Array.ConvertAll(line.Split(','),int.Parse);
                Array.Clear(contacts,0,size);Array.Clear(used,0,size);
                foreach(int v in q)Mark(v,1);
                for(cut=0;cut+low<q.Length;cut++) {
                    int end=Math.Min(high,q.Length-1-cut);
                    for(int h=1;h<=end;h++) {
                        if(h>1)Mark(q[cut+h-1],-1);
                        if(h<low)continue;
                        source=q[cut];dest=q[cut+h];length=h+2;
                        if(onlyGeodesic && weight[source^dest]!=h)continue;
                        ++counts[h,0];
                        if(weight[source^dest]==1 || !Reachable())continue;
                        ++counts[h,1];stopped=positive=false;queryNodes=0;route[0]=source;Grow(source,0);
                        counts[h,2]+=queryNodes;
                        if(stopped){++counts[h,3];output.WriteLine("OPEN "+index+" "+cut+" "+h);}
                        if(positive){++counts[h,4];if(n==9 && q.Length==191)return;}
                    }
                    for(int h=2;h<=end;h++)Mark(q[cut+h-1],1);
                }
                ++index;
            }
            for(int h=low;h<=high;h++)output.WriteLine("COUNT "+h+" "+String.Join(" ",
                Enumerable.Range(0,5).Select(i=>counts[h,i])));
        }
    }
}
