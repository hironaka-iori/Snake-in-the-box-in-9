using System;
using System.Collections.Generic;
using System.IO;

// The retained graph is induced. Every added vertex in a connected answer can
// be ordered to touch a previously selected vertex, and all its contacts count.
class Edits
{
    static readonly int[][] Near=new int[512][];
    int[] walk;
    bool[] original=new bool[512],selected=new bool[512];
    int[] degree=new int[512],visited=new int[512],queue=new int[512];
    int visit=0,edgeCount=0,count=0;
    List<int> defects=new List<int>(),initialTips=new List<int>();
    long deleteCases,degreeCases,additionOrders,connectedChecks;
    int[] answer;
    int lostA,lostB,newA,newB;
    int caseNumber;
    StreamWriter output;

    void Change(int v,bool add)
    {
        int d=add?1:-1;
        selected[v]=add;
        count+=d;edgeCount+=d*degree[v];
        foreach(int w in Near[v]) degree[w]+=d;
    }
    bool FullPath()
    {
        if(count<193 || edgeCount!=count-1) return false;
        connectedChecks++;
        int start=-1;
        foreach(int v in walk) if(selected[v] && degree[v]==1) { start=v;break; }
        if(start<0 && newA>=0 && degree[newA]==1) start=newA;
        if(start<0 && newB>=0 && degree[newB]==1) start=newB;
        if(start<0) return false;
        ++visit;
        int used=0,at=start;
        while(at>=0)
        {
            visited[at]=visit;queue[used++]=at;
            int nxt=-1;
            foreach(int w in Near[at]) if(selected[w] && visited[w]!=visit)
            {
                if(nxt>=0) throw new Exception("Unpropagated extra edge");
                nxt=w;
            }
            at=nxt;
        }
        if(used!=count) return false;
        answer=new int[count];Array.Copy(queue,answer,count);
        return true;
    }
    List<int> Possible(List<int> tips)
    {
        var result=new List<int>();
        foreach(int u in tips)
        {
            if(!selected[u] || degree[u]>=2) continue;
            foreach(int v in Near[u])
            {
                if(original[v] || selected[v] || degree[v]>2 || result.Contains(v)) continue;
                bool allowed=true;
                foreach(int w in Near[v]) if(selected[w] && degree[w]>=2) { allowed=false;break; }
                if(allowed)result.Add(v);
            }
        }
        return result;
    }
    bool Search(int a,int b)
    {
        deleteCases++;
        lostA=a;lostB=b;newA=-1;newB=-1;
        // Only vertices of excessive degree in W could still exceed degree two.
        foreach(int v in defects) if(selected[v] && degree[v]>2) return false;
        // Two added vertices create at most four edges in total.
        if(edgeCount>count-1 || edgeCount<count-3 || count+2<193) return false;
        degreeCases++;
        if(FullPath()) return true;
        var tips=new List<int>(initialTips);
        if(a>=0) tips.AddRange(Near[a]);
        if(b>=0) tips.AddRange(Near[b]);
        var options=Possible(tips);
        foreach(int x in options)
        {
            Change(x,true);newA=x;additionOrders++;
            if(FullPath()) return true;
            if(edgeCount<=count-1 && edgeCount>=count-2 && count+1>=193)
            {
                tips.Add(x);
                foreach(int y in Possible(tips))
                {
                    // A pair with both vertices adjacent to the retained set may
                    // be built in either order. Keep exactly the smaller-first order.
                    bool meetsOld=false;
                    foreach(int w in Near[y]) if(selected[w] && w!=x) { meetsOld=true;break; }
                    if(meetsOld && y<x) continue;
                    Change(y,true);newB=y;additionOrders++;
                    if(FullPath()) return true;
                    Change(y,false);newB=-1;
                }
                tips.RemoveAt(tips.Count-1);
            }
            Change(x,false);newA=-1;
        }
        return false;
    }
    void Run()
    {
        foreach(int v in walk) { original[v]=true;Change(v,true); }
        foreach(int v in walk)
        {
            if(degree[v]>2) defects.Add(v);
            if(degree[v]<2) initialTips.Add(v);
        }
        bool done=Search(-1,-1);
        for(int i=0;i<walk.Length && !done;i++)
        {
            int a=walk[i];Change(a,false);
            done=Search(a,-1);
            for(int j=i+1;j<walk.Length && !done;j++)
            {
                int b=walk[j];Change(b,false);
                done=Search(a,b);
                if(!done) Change(b,true);
            }
            if(!done) Change(a,true);
        }
        output.Write("{\"case\":"+caseNumber+",\"deletion_sets\":"+deleteCases+
            ",\"admissible_after_degree_and_size\":"+degreeCases+",\"added_sets\":"+additionOrders+
            ",\"connectivity_checks\":"+connectedChecks);
        if(done)
            output.Write(",\"removed\":["+string.Join(",",Nonnegative(lostA,lostB))+
                "],\"added\":["+string.Join(",",Nonnegative(newA,newB))+
                "],\"path\":["+string.Join(",",answer)+"]");
        output.WriteLine("}");
    }
    static List<int> Nonnegative(int a,int b)
    {
        var list=new List<int>();
        if(a>=0)list.Add(a);if(b>=0)list.Add(b);
        return list;
    }
    static void Main(string[] args)
    {
        for(int v=0;v<512;v++)
        {
            Near[v]=new int[9];for(int a=0;a<9;a++) Near[v][a]=v^(1<<a);
        }
        int i=0;
        using(var writer=new StreamWriter(args[1]))
        foreach(string line in File.ReadLines(args[0]))
        {
            var item=new Edits{walk=Array.ConvertAll(line.Split(','),int.Parse),caseNumber=i++,output=writer};
            item.Run();
            if(item.answer!=null) break;
        }
    }
}
