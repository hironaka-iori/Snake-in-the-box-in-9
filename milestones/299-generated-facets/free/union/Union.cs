using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;

// Each input is a set of cube vertices. Endpoints and the visiting order are free.
class UnionSearch
{
    class Job {
        public int id, slack;
        public int[] sites;
    }
    static int goal, limit, nodes, size, even, stamp, usedStamp, rootSlack;
    static int[] colour=new int[512], degree=new int[512], seen=new int[512], used=new int[512];
    static int[][] near=new int[512][];
    static bool[] live=new bool[512];
    static int[] queue=new int[512], walk;
    static Job job;
    static Stopwatch timer;
    static double seconds;

    static void Load(Job j) {
        job=j;Array.Clear(live,0,512);even=0;size=j.sites.Length;
        foreach(int v in j.sites){live[v]=true;if(colour[v]==0)even++;}
        foreach(int v in j.sites){int n=0;foreach(int w in near[v])if(live[w])n++;degree[v]=n;}
        nodes=0;walk=null;rootSlack=-1;
    }
    static void Occupy(int v,bool on) {
        live[v]=on;int d=on?1:-1;size+=d;if(colour[v]==0)even+=d;
        foreach(int w in near[v])degree[w]+=d;
    }
    static int ColourBound(int n,int e) {return Math.Min(n,2*Math.Min(e,n-e)+1);}

    // A path occupies one component. All jobs have fewer than twice goal vertices.
    // Record the only component with sufficient room and discard every other one.
    static int[] OutsideComponent() {
        ++stamp;int[] only=null;int components=0;
        foreach(int u in job.sites)if(live[u]&&seen[u]!=stamp){
            int n=1,e=0;queue[0]=u;seen[u]=stamp;++components;
            for(int k=0;k<n;k++){
                int v=queue[k];if(colour[v]==0)e++;
                foreach(int w in near[v])if(live[w]&&seen[w]!=stamp){seen[w]=stamp;queue[n++]=w;}
            }
            if(n==size)return new int[0];
            if(ColourBound(n,e)>=goal){only=new int[n];Array.Copy(queue,only,n);}
        }
        if(only==null)return null;
        ++stamp;foreach(int v in only)seen[v]=stamp;
        return job.sites.Where(v=>live[v]&&seen[v]!=stamp).ToArray();
    }

    // Every unbroken three-leaf star in the induced graph requires a deletion.
    // A packing uses disjoint supports; the second packing reserves every leaf
    // before counting its stars, so its star and leaf deletion costs can be added.
    static int Pack(bool reserveLeaves,int leaves,int maximum,int cutoff) {
        int result=reserveLeaves?Math.Max(0,leaves-2):0;
        if(result>cutoff)return result;
        ++usedStamp;int[] choice=new int[3];
        for(int d=maximum;d>=3;--d)foreach(int v in job.sites)if(live[v]&&degree[v]==d&&used[v]!=usedStamp){
            int n=0;
            foreach(int w in near[v]){
                if(!live[w]||used[w]==usedStamp||(reserveLeaves&&degree[w]<=1))continue;
                int pos=n;
                while(pos>0&&degree[choice[pos-1]]>degree[w]){if(pos<3)choice[pos]=choice[pos-1];--pos;}
                if(pos<3)choice[pos]=w;if(n<3)n++;
            }
            if(n==3){
                used[v]=used[choice[0]]=used[choice[1]]=used[choice[2]]=usedStamp;
                if(++result>cutoff)return result;
            }
        }
        return result;
    }
    static bool SaveSimple(int edgeEnd) {
        int u=edgeEnd<0?job.sites.First(v=>live[v]):edgeEnd;
        int n=size-(edgeEnd<0?1:0);
        if(n<goal)return false;
        walk=new int[n];int old=-1;
        for(int k=0;k<n;k++){walk[k]=u;int next=-1;
            foreach(int w in near[u])if(live[w]&&w!=old){next=w;break;}
            old=u;u=next;
        }
        return true;
    }

    // -1 is an exclusion, 0 a limit, 1 a witness, 2 a case awaiting branching.
    static int Inspect(bool preview) {
        int leaves=0,tip=-1,maximum=0,centre=-1,score=-1;
        foreach(int v in job.sites)if(live[v]){
            if(degree[v]==1){leaves++;tip=v;}
            if(degree[v]<3||degree[v]<maximum)continue;
            int s=0;foreach(int w in near[v])if(live[w])s+=degree[w];
            if(degree[v]>maximum||s>score){centre=v;maximum=degree[v];score=s;}
        }
        if(maximum<3)return SaveSimple(tip)?1:-1;
        int budget=size-goal;
        if(leaves-2>budget)return -1;
        int first=Pack(false,leaves,maximum,budget);
        if(first>budget)return -1;
        int second=Pack(true,leaves,maximum,budget);
        if(second>budget)return -1;
        if(nodes==1)rootSlack=budget-Math.Max(first,second);
        if(preview)return 2;
        int[] branch;
        if(leaves>2)branch=job.sites.Where(v=>live[v]&&degree[v]==1)
                             .OrderByDescending(v=>near[v].Where(w=>live[w]).Sum(w=>degree[w])).Take(3).ToArray();
        else branch=new[]{centre}.Concat(near[centre].Where(w=>live[w])
                                 .OrderByDescending(w=>degree[w]).Take(3)).ToArray();
        foreach(int vertex in branch){
            Occupy(vertex,false);int code=Search(false);Occupy(vertex,true);
            if(code>=0)return code;
        }
        return -1;
    }
    static int Search(bool preview) {
        if(!preview&&(nodes>=limit||((nodes&255)==0&&timer.Elapsed.TotalSeconds>=seconds)))return 0;
        ++nodes;
        if(ColourBound(size,even)<goal)return -1;
        int[] outside=OutsideComponent();
        if(outside==null)return -1;
        foreach(int v in outside)Occupy(v,false);
        int result=Inspect(preview);
        foreach(int v in outside)Occupy(v,true);
        return result;
    }
    static void Emit(int id,int verdict) {
        string seq=verdict==1?string.Join(",",walk):"-";
        Console.WriteLine(id+" "+verdict+" "+nodes+" "+rootSlack+" "+seq);
    }
    static void Main(string[] args) {
        for(int v=0;v<512;v++){
            colour[v]=v==0?0:colour[v>>1]^(v&1);
            near[v]=Enumerable.Range(0,9).Select(i=>v^(1<<i)).ToArray();
        }
        goal=int.Parse(args[1])+1;limit=int.Parse(args[2]);seconds=double.Parse(args[3],System.Globalization.CultureInfo.InvariantCulture);
        timer=Stopwatch.StartNew();
        var survivors=new List<Job>();
        foreach(string line in File.ReadLines(args[0])){
            string[] fields=line.Split(' ');
            Job j=new Job{id=int.Parse(fields[0]),sites=Array.ConvertAll(fields[1].Split(','),int.Parse)};
            Load(j);int code=Search(true);
            if(code==2){j.slack=rootSlack;survivors.Add(j);}
            else{Emit(j.id,code);if(code==1)return;}
        }
        foreach(Job j in survivors.OrderByDescending(z=>z.slack).ThenBy(z=>z.sites.Length).ThenBy(z=>z.id)){
            if(timer.Elapsed.TotalSeconds>=seconds)break;
            Load(j);int code=Search(false);Emit(j.id,code);if(code==1)return;
        }
    }
}
