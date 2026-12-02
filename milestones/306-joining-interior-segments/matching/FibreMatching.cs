using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

// Bound the number of edges in every reconstruction with the given unordered
// projected edge multiplicities and endpoints, using bipartite matching.
class FibreMatching {
    static readonly int[] weight = new int[512];
    static int n, k, baseDim, fibres;
    static int[] components, steps, saturated, largest;
    static bool[,,,,] allowed;
    static int[] baseSite, corner, actual, visits, limit;
    static int[,] crossing, adjacency;
    static int[] count, mate, leftMate, seen, reachable;
    static int stamp, visitStamp;
    static int Bit(int x) {
        int b=0;while((1<<b)!=x)b++;
        return b;
    }
    static void PrepareMasks() {
        int corners=1<<k, masks=1<<corners;
        components=new int[masks];steps=new int[masks];saturated=new int[masks];largest=new int[5];
        for(int mask=1;mask<masks;mask++) {
            int c=0, degreeSum=0, visited=0; bool legal=true;
            for(int p=0;p<corners;p++) if((mask&(1<<p))!=0) {
                int d=0;
                for(int j=0;j<k;j++)if((mask&(1<<(p^(1<<j))))!=0)d++;
                if(d>2)legal=false;
                if(d==2)saturated[mask]|=1<<p;
                degreeSum+=d;
                if((visited&(1<<p))!=0)continue;
                c++; int frontier=1<<p;visited|=frontier;
                while(frontier!=0) {
                    int z=frontier&(-frontier);frontier^=z;
                    int u=Bit(z);
                    for(int j=0;j<k;j++) {
                        int v=1<<(u^(1<<j));
                        if((v&mask)!=0 && (v&visited)==0){frontier|=v;visited|=v;}
                    }
                }
            }
            if(!legal||degreeSum/2!=weight[mask]-c)continue;
            components[mask]=c;steps[mask]=weight[mask]-c;
            largest[c]=Math.Max(largest[c],steps[mask]);
        }
        allowed=new bool[5,5,9,5,5];
        for(int a=1;a<masks;a++)if(components[a]>0)
            for(int b=1;b<masks;b++)if(components[b]>0) {
                int shared=a&b;
                if((shared&(saturated[a]|saturated[b]))!=0)continue;
                int h=weight[shared];
                for(int i=0;i<=steps[a];i++)
                    for(int j=0;j<=steps[b];j++)allowed[components[a],components[b],h,i,j]=true;
            }
    }
    static void Projection(int axes) {
        for(int p=0;p<(1<<n);p++) {
            int a=0,u=0,j=0,t=0;
            for(int b=0;b<n;b++)
                if((axes&(1<<b))!=0)a|=((p>>b)&1)<<j++;
                else u|=((p>>b)&1)<<t++;
            baseSite[p]=u; corner[p]=a;
        }
    }
    static bool Augment(int a) {
        for(int z=0;z<count[a];z++) {
            int b=adjacency[a,z];
            if(seen[b]==stamp)continue;
            seen[b]=stamp;
            if(mate[b]<0||Augment(mate[b])){mate[b]=a;leftMate[a]=b;return true;}
        }
        return false;
    }
    static void MarkReachable(int a) {
        reachable[a]=visitStamp;
        for(int z=0;z<count[a];z++) {
            int b=adjacency[a,z];
            if(b==leftMate[a]||reachable[b]==visitStamp)continue;
            reachable[b]=visitStamp;
            if(mate[b]<0)throw new Exception("Unmatched end of augmenting path");
            if(reachable[mate[b]]!=visitStamp)MarkReachable(mate[b]);
        }
    }
    static void Record(int[] vertices,int donor,int axes,StreamWriter writer) {
        Array.Clear(actual,0,fibres);Array.Clear(visits,0,fibres);Array.Clear(crossing,0,crossing.Length);
        int ordinary=0,previous=-1;
        foreach(int v in vertices){
            int u=baseSite[v];actual[u]|=1<<corner[v];
            if(u!=previous){
                visits[u]++;
                if(previous>=0){int b=Bit(u^previous);crossing[u,b]++;crossing[previous,b]++;ordinary++;}
            }
            previous=u;
        }
        int simple=0,clones=0;
        for(int u=0;u<fibres;u++)if(visits[u]>0){
            if(components[actual[u]]!=visits[u])throw new Exception("Non-induced seed fibre");
            limit[u]=largest[visits[u]];simple+=limit[u];
            for(int b=0;b<baseDim;b++){
                int v=u^(1<<b),h=crossing[u,b];
                if(visits[v]==0)continue;
                if(h!=weight[actual[u]&actual[v]])throw new Exception("Seed crossing multiplicity");
                while(limit[u]>=0 && !allowed[visits[u],visits[v],h,limit[u],0])limit[u]--;
                if(limit[u]<steps[actual[u]])throw new Exception("Seed violates size bound");
            }
            clones+=limit[u];
        }
        Array.Clear(count,0,count.Length);
        for(int i=0;i<mate.Length;i++)mate[i]=leftMate[i]=-1;
        for(int u=0;u<fibres;u++)if(visits[u]>0 && weight[u]%2==0)
            for(int b=0;b<baseDim;b++) {
                int v=u^(1<<b);if(visits[v]==0)continue;
                int h=crossing[u,b];
                for(int i=1;i<=limit[u];i++)for(int j=1;j<=limit[v];j++)
                    if(!allowed[visits[u],visits[v],h,i,j]) {
                        int a=4*u+i-1,other=4*v+j-1;
                        adjacency[a,count[a]++]=other;
                    }
            }
        int matching=0;
        for(int u=0;u<fibres;u++)if(visits[u]>0 && weight[u]%2==0)
            for(int i=1;i<=limit[u];i++){stamp++;if(Augment(4*u+i-1))matching++;}
        int cover=0;visitStamp++;
        for(int u=0;u<fibres;u++)if(visits[u]>0 && weight[u]%2==0)
            for(int i=1;i<=limit[u];i++){
                int a=4*u+i-1;
                if(leftMate[a]<0 && reachable[a]!=visitStamp)MarkReachable(a);
            }
        for(int u=0;u<fibres;u++)if(visits[u]>0)
            for(int i=1;i<=limit[u];i++){
                int a=4*u+i-1;
                bool left=weight[u]%2==0, chosen=(reachable[a]==visitStamp)!=left;
                if(chosen)cover++;
                else if(left)
                    for(int j=0;j<count[a];j++)if(reachable[adjacency[a,j]]!=visitStamp)
                        throw new Exception("Vertex cover omits an edge");
            }
        if(cover!=matching || ordinary+clones-matching<vertices.Length-1)
            throw new Exception("Invalid matching bound");
        writer.WriteLine("{0},{1},{2},{3},{4},{5},{6},{7}",donor,axes,vertices.Length-1,ordinary,simple,clones,matching,ordinary+clones-matching);
    }
    static void Main(string[] args) {
        n=int.Parse(args[1]);k=int.Parse(args[2]);baseDim=n-k;fibres=1<<baseDim;
        for(int i=1;i<weight.Length;i++)weight[i]=weight[i>>1]+(i&1);
        PrepareMasks();
        baseSite=new int[1<<n];corner=new int[1<<n];actual=new int[fibres];visits=new int[fibres];
        limit=new int[fibres];crossing=new int[fibres,baseDim];
        int slots=4*fibres;adjacency=new int[slots,4*baseDim];mate=new int[slots];leftMate=new int[slots];
        seen=new int[slots];count=new int[slots];reachable=new int[slots];
        int[][] paths=File.ReadAllLines(args[0]).Select(s=>Array.ConvertAll(s.Split(','),int.Parse)).ToArray();
        using(var writer=new StreamWriter(args[3])){
            writer.WriteLine("donor,axes_mask,donor_edges,ordinary,site_capacity,clones,matching,upper");
            for(int axes=1;axes<(1<<n);axes++)if(weight[axes]==k){
                Projection(axes);
                for(int d=0;d<paths.Length;d++)Record(paths[d],d,axes,writer);
            }
        }
    }
}
