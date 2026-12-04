using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

class TwoPaths {
    static int dim, space, target, budget, id, fixedLength, first, states, stamp;
    static int[] q, neighbourCount, blocked, seen, queue, parity, bound, starts, ends, cuts;
    static int[][] adj, paths;
    static bool[][] domain;
    static bool[] fixedSite;
    static int[] lengths;
    static bool found;
    static StreamWriter output;
    static bool Adj(int u,int v){int h=u^v;return h!=0&&(h&(h-1))==0;}
    static void Mark(int v,int delta) {blocked[v]+=delta;foreach(int w in adj[v])blocked[w]+=delta;}
    static int Capacity(int i,int head,int length){
        int t=ends[i],h=0,z=1,odds=parity[head],evens=1-odds;
        bool reaches=false;stamp++;queue[0]=head;seen[head]=stamp;
        while(h<z){
            int v=queue[h++];
            foreach(int w in adj[v]){
                if(seen[w]==stamp||!domain[i][w])continue;
                if(w==t){reaches=true;continue;}
                if(blocked[w]!=(length>0&&Adj(w,head)?1:0))continue;
                seen[w]=stamp;queue[z++]=w;if(parity[w]==0)evens++;else odds++;
            }
        }
        if(!reaches)return -1;
        if(parity[t]==0)evens++;else odds++;
        return parity[t]!=parity[head]?2*Math.Min(evens,odds)-1:
            2*Math.Min(evens-(parity[t]==0?1:0),odds-(parity[t]==1?1:0));
    }
    static void Finish(int i,int length,int fixedEdges){
        lengths[i]=length;
        if(i==first){
            int other=1-i, next=fixedEdges+length;
            int possible=Capacity(other,starts[other],0);
            if(possible>=0&&possible+next>=target)Visit(other,starts[other],0,next,0);
        }else if(fixedEdges+length>=target){
            var path=new List<int>();
            path.AddRange(q.Take(cuts[0]+1));path.AddRange(paths[0].Take(lengths[0]-1));
            path.AddRange(q.Skip(cuts[1]).Take(cuts[2]-cuts[1]+1));path.AddRange(paths[1].Take(lengths[1]-1));path.AddRange(q.Skip(cuts[3]));
            output.WriteLine("W "+id+" "+string.Join(",",path));found=true;
        }
    }
    static void Visit(int i,int u,int length,int fixedEdges,int otherBound){
        if(states>=budget||found)return;states++;
        if(Adj(u,ends[i])){Finish(i,length+1,fixedEdges);return;}
        if(length%5==0){
            int max=Capacity(i,u,length);
            if(max<0||fixedEdges+length+otherBound+max<target)return;
        }
        foreach(int v in adj[u]){
            if(!domain[i][v]||v==starts[i]||v==ends[i]||blocked[v]!=(length>0?1:0))continue;
            if(length>0&&Adj(v,starts[i]))continue;
            paths[i][length]=v;Mark(v,1);
            Visit(i,v,length+1,fixedEdges,otherBound);Mark(v,-1);
            if(found||states>=budget)return;
        }
    }
    static void Solve(){
        starts=new[]{q[cuts[0]],q[cuts[2]]};ends=new[]{q[cuts[1]],q[cuts[3]]};
        Array.Clear(fixedSite,0,space);Array.Clear(neighbourCount,0,space);
        fixedLength=q.Length-1-cuts[1]+cuts[0]-cuts[3]+cuts[2];
        for(int j=0;j<q.Length;j++){
            if((j>cuts[0]&&j<cuts[1])||(j>cuts[2]&&j<cuts[3]))continue;
            fixedSite[q[j]]=true;foreach(int w in adj[q[j]])neighbourCount[w]++;
        }
        for(int i=0;i<2;i++){
            int s=starts[i],t=ends[i];
            for(int w=0;w<space;w++)domain[i][w]=w==s||w==t||(!fixedSite[w]&&neighbourCount[w]==(Adj(w,s)?1:0)+(Adj(w,t)?1:0));
            bound[i]=Capacity(i,s,0);
        }
        first=bound[0]<bound[1]?0:1;states=0;
        int upper=fixedLength+bound[0]+bound[1];
        bool search=upper>=target&&bound[0]>=0&&bound[1]>=0;
        if(search)Visit(first,starts[first],0,fixedLength,bound[1-first]);
        output.WriteLine("S "+id+" "+upper+" "+states+" "+(found?"witness":search&&states>=budget?"cap":"excluded"));
        output.Flush();
    }
    static int[] Parse(string s){return Array.ConvertAll(s.Split(','),int.Parse);}
    public static void Main(string[] args){
        dim=int.Parse(args[2]);space=1<<dim;target=int.Parse(args[3]);budget=int.Parse(args[4]);
        blocked=new int[space];seen=new int[space];queue=new int[space];parity=new int[space];fixedSite=new bool[space];neighbourCount=new int[space];
        paths=new[]{new int[space],new int[space]};domain=new[]{new bool[space],new bool[space]};bound=new int[2];lengths=new int[2];
        adj=new int[space][];for(int v=0;v<space;v++){adj[v]=Enumerable.Range(0,dim).Select(i=>v^(1<<i)).ToArray();if(v>0)parity[v]=1-parity[v&(v-1)];}
        using(output=new StreamWriter(args[1]))foreach(string row in File.ReadLines(args[0])){
            string[] fields=row.Split(' ');id=int.Parse(fields[0]);cuts=Parse(fields[1]);q=Parse(fields[2]);Solve();if(found)break;
        }
    }
}
