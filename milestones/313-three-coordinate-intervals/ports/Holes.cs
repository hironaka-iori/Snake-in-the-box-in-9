using System;
using System.Linq;
using System.Collections.Generic;
partial class Connect {
    struct Span {public int from,to;public Span(int i,int j){from=i;to=j;}}
    static void calculate(){
        int m=donor.Length;at=Enumerable.Repeat(-1,H).ToArray();for(int i=0;i<m;i++)at[donor[i]]=i;
        var holes=new List<int>();for(int x=0;x<H;x++){if(at[x]>=0)continue;bool clean=true;for(int b=0;b<n&&clean;b++)clean=at[neighbours[x,b]]<0;if(clean)holes.Add(x);}
        var lists=new List<Span>[H];long possible=0;int masks=0;
        for(int h=1;h<H;h++)if(weight(h)>=minK&&weight(h)<=maxK)scans+=(long)(m-1)*(m-2)/2;
        for(int u=0;u<holes.Count;u++)for(int v=u+1;v<holes.Count;v++){
            int diff=holes[u]^holes[v];
            for(int i=outer;i<m-outer;i++){
                int j=at[donor[i]^diff];if(j<i+2||j>=m-outer)continue;
                for(int d=0;d<2;d++){int h=donor[i]^holes[d==0?u:v],w=weight(h);if(w<minK||w>maxK)continue;
                    if(lists[h]==null){lists[h]=new List<Span>();masks++;}lists[h].Add(new Span(i,j));possible++;}
            }
        }
        min=new int[m];max=new int[m];
        for(delta=1;delta<H&&!stop;delta++){
            if(lists[delta]==null)continue;k=weight(delta);
            for(int i=0;i<m;i++){int v=donor[i]^delta;min[i]=at[v]>=0?at[v]:m;max[i]=at[v];
                for(int b=0;b<n;b++){int j=at[neighbours[v,b]];if(j>=0){min[i]=Math.Min(min[i],j);max[i]=Math.Max(max[i],j);}}}
            foreach(Span s in lists[delta]){lo=s.from;hi=s.to;bool good=true;for(int i=lo+1;i<hi&&good;i++)if(min[i]<=lo||max[i]>=hi)good=false;
                if(good)chart();if(stop)break;}
        }
        writer.WriteLine("H "+id+" "+holes.Count+" "+possible+" "+masks);
    }
}
