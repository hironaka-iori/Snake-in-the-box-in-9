using System;
using System.IO;
using System.Collections.Generic;

// All indices of omitted vertices refer to positions in the original path.
class Overlap {
    const int N=192, Q=512, W=5;
    readonly int[] path, index=new int[Q], outside=new int[320];
    readonly int[,] binom=new int[N+1,4], near=new int[Q,9];
    readonly int[][] contacts=new int[320][];
    readonly ulong[,] ports=new ulong[N,W];
    readonly int[] offset=new int[4], deletion=new int[3], extras=new int[3], empty=new int[0];
    readonly int cap;
    readonly ulong[] bank, common=new ulong[W], active=new ulong[W];
    readonly ushort[] count;
    readonly long[,] stats=new long[4,8];
    readonly long[] templates=new long[4];
    readonly List<int>[] minimalRanks=new List<int>[320];
    int commonCount, loss, runs, nCandidate;
    int[] left=new int[4], right=new int[4], candidate=new int[320], parent=new int[Q], degree=new int[Q], witness;
    bool[] present=new bool[Q], accessible=new bool[Q];
    int[] queue=new int[Q];

    Overlap(int[] p,int k) {
        path=p; cap=k;
        for(int i=0;i<Q;i++) {
            index[i]=-1;
            for(int b=0;b<9;b++) near[i,b]=i^(1<<b);
        }
        for(int i=0;i<N;i++) index[path[i]]=i;
        for(int i=0;i<=N;i++){
            binom[i,0]=1;
            for(int j=1;j<=3 && j<=i;j++) binom[i,j]=binom[i-1,j]+binom[i-1,j-1];
        }
        int total=0;
        for(int s=0;s<=k;s++){offset[s]=total;total+=binom[N,s];}
        bank=new ulong[total*W]; count=new ushort[total];
        int id=0;
        for(int v=0;v<Q;v++) if(index[v]<0){
            outside[id]=v;
            minimalRanks[id]=new List<int>();
            var list=new List<int>();
            for(int b=0;b<9;b++){int t=index[near[v,b]];if(t>=0){list.Add(t);ports[t,id>>6]|=1UL<<(id&63);}}
            contacts[id++]=list.ToArray();
        }
    }
    static bool Has(int[] d,int n,int v) {
        for(int i=0;i<n;i++) if(d[i]==v)return true;
        return false;
    }
    bool Good(int[] c,int[] d,int n) {
        int alive=0;
        foreach(int i in c) if(!Has(d,n,i)) {
            if(++alive>2)return false;
            if(i>0 && i+1<N && !Has(d,n,i-1) && !Has(d,n,i+1))return false;
        }
        return true;
    }
    void MakeTemplates(int id) {
        var c=contacts[id];
        if(c.Length>cap+2)return;
        if(Good(c,empty,0)){
            common[id>>6]|=1UL<<(id&63);commonCount++;templates[0]++;minimalRanks[id].Add(0);return;
        }
        // Every minimal deletion belongs to a contact or an old neighbour of a contact.
        var local=new SortedSet<int>();
        foreach(int i in c){local.Add(i);if(i>0)local.Add(i-1);if(i+1<N)local.Add(i+1);}
        var positions=new int[local.Count];local.CopyTo(positions);
        EnumerateTemplates(id,c,positions,new int[3],0,0);
    }
    void EnumerateTemplates(int id,int[] c,int[] local,int[] t,int depth,int start) {
        if(depth>0 && Good(c,t,depth)){
            // Test minimality directly, since other coordinate orderings can yield a smaller template.
            var smaller=new int[3];
            for(int skip=0;skip<depth;skip++){
                int n=0;for(int j=0;j<depth;j++)if(j!=skip)smaller[n++]=t[j];
                if(Good(c,smaller,n))return;
            }
            templates[depth]++;MarkSupersets(id,t,depth,0,0);return;
        }
        if(depth==cap)return;
        for(int j=start;j<local.Length;j++){
            t[depth]=local[j];EnumerateTemplates(id,c,local,t,depth+1,j+1);
        }
    }
    void MarkSupersets(int id,int[] t,int n,int m,int start) {
        int rank=offset[n+m],a=0,b=0;
        for(int j=1;j<=n+m;j++){
            int v=(b==m || (a<n && t[a]<extras[b]))?t[a++]:extras[b++];
            rank+=binom[v,j];
        }
        if(m==0)minimalRanks[id].Add(rank);
        int cell=rank*W+(id>>6);ulong bit=1UL<<(id&63);
        if((bank[cell]&bit)==0){bank[cell]|=bit;count[rank]++;}
        if(n+m==cap)return;
        for(int i=start;i<N;i++)if(!Has(t,n,i)){
            extras[m]=i;MarkSupersets(id,t,n,m+1,i+1);
        }
    }
    int PortCount(int indexInPath) {
        int n=0;
        for(int i=0;i<W;i++){
            ulong a=active[i]&ports[indexInPath,i];
            if(a==0)continue;
            if(n!=0 || (a&(a-1))!=0)return 2;
            n=1;
        }
        return n;
    }
    bool EndpointBound() {
        runs=0;int start=0,forced=0;
        for(int j=0;j<=loss;j++){
            int stop=j==loss?N:deletion[j];
            if(start<stop){
                left[runs]=start;right[runs++]=stop-1;
                if(start==stop-1){
                    int p=PortCount(start);
                    if(p==0)return false;
                    if(p==1)forced++;
                }else{
                    int p=PortCount(start),q=PortCount(stop-1);
                    if(p==0 && q==0)return false;
                    if(p==0)forced++;
                    if(q==0)forced++;
                }
                if(forced>2)return false;
            }
            start=stop+1;
        }
        return true;
    }
    int Root(int x){while(parent[x]!=x)x=parent[x];return x;}
    void Recover() {
        int endpoint=-1,n=0;for(int v=0;v<Q;v++)if(present[v]){n++;if(degree[v]==1)endpoint=v;}
        if(endpoint<0)throw new Exception("missing endpoint");
        int prev=-1,current=endpoint;
        witness=new int[n];
        for(int i=0;i<n;i++){
            witness[i]=current;int next=-1;
            for(int b=0;b<9;b++){int u=near[current,b];if(present[u] && u!=prev){if(next>=0)throw new Exception("branch");next=u;}}
            prev=current;current=next;
        }
        if(current!=-1)throw new Exception("not a path");
    }
    bool AddSubsets(int from,int chosen,int components) {
        stats[loss,6]++;
        for(int i=from;i<nCandidate && chosen+nCandidate-i>=loss+1;i++){
            int v=candidate[i],a=-1,b=-1;bool blocked=false;
            for(int j=0;j<9;j++){
                int u=near[v,j];if(!present[u])continue;
                if(degree[u]>=2 || b>=0){blocked=true;break;}
                if(a<0)a=u;else b=u;
            }
            if(blocked)continue;
            int ra=a<0?-1:Root(a),rb=b<0?-1:Root(b);
            if(ra>=0 && ra==rb)continue;
            present[v]=true;parent[v]=v;degree[v]=0;
            int nc=components+1;
            if(a>=0){parent[ra]=v;degree[a]++;degree[v]++;nc--;}
            if(b>=0){parent[rb]=v;degree[b]++;degree[v]++;nc--;}
            if(nc==1 && chosen+1>=loss+1){Recover();return true;}
            if(AddSubsets(i+1,chosen+1,nc))return true;
            if(b>=0){parent[rb]=rb;degree[b]--;}
            if(a>=0){parent[ra]=ra;degree[a]--;}
            present[v]=false;
        }
        return false;
    }
    bool Case(int rank) {
        stats[loss,0]++;
        if(count[rank]+commonCount<loss+1)return false;
        stats[loss,1]++;
        for(int w=0;w<W;w++)active[w]=bank[rank*W+w]|common[w];
        if(!EndpointBound())return false;
        stats[loss,2]++;
        Array.Clear(present,0,Q);Array.Clear(accessible,0,Q);
        for(int r=0;r<runs;r++)for(int i=left[r];i<=right[r];i++){
            int v=path[i];present[v]=true;accessible[v]=true;parent[v]=path[left[r]];degree[v]=(i>left[r]?1:0)+(i<right[r]?1:0);
        }
        for(int id=0;id<outside.Length;id++)if((active[id>>6]&(1UL<<(id&63)))!=0)accessible[outside[id]]=true;
        int n=1;queue[0]=path[left[0]];accessible[queue[0]]=false;nCandidate=0;
        for(int i=0;i<n;i++){
            int v=queue[i];if(index[v]<0)candidate[nCandidate++]=v;
            for(int j=0;j<9;j++){int u=near[v,j];if(accessible[u]){accessible[u]=false;queue[n++]=u;}}
        }
        if(n-nCandidate!=N-loss)return false;
        stats[loss,3]++;
        if(nCandidate<loss+1)return false;
        stats[loss,4]++;stats[loss,5]=Math.Max(stats[loss,5],nCandidate);
        return AddSubsets(0,0,runs);
    }
    bool Walk(int d,int j,int lo,int rank) {
        if(j==d)return Case(rank);
        for(int i=lo;i<=N-(d-j);i++){
            deletion[j]=i;
            if(Walk(d,j+1,i+1,rank+binom[i,j+1]))return true;
        }
        return false;
    }
    public static void Main(string[] args){
        int k=int.Parse(args[0]);string[] lines=File.ReadAllLines(args[1]);
        using(var output=new StreamWriter(args[2],true))
        using(var inventory=new StreamWriter(args[3],true)){
            foreach(string line in lines){
                var fields=line.Split('\t');
                var p=Array.ConvertAll(fields[1].Split(','),int.Parse);
                var work=new Overlap(p,k);
                for(int i=0;i<320;i++)work.MakeTemplates(i);
                for(int i=0;i<320;i++){
                    work.minimalRanks[i].Sort();
                    inventory.WriteLine(fields[0]+"\t"+work.outside[i]+"\t"+String.Join(",",work.minimalRanks[i]));
                }
                inventory.Flush();
                for(int d=0;d<=k;d++){
                    work.loss=d;bool found=work.Walk(d,0,0,work.offset[d]);
                    if(!found && work.stats[d,0]!=work.binom[N,d])throw new Exception("incomplete coverage");
                    var measures=new long[7];for(int j=0;j<7;j++)measures[j]=work.stats[d,j];
                    output.WriteLine(fields[0]+"\t"+d+"\t"+String.Join(",",measures)+"\t"+String.Join(",",work.templates)+"\t"+(found?String.Join(",",work.witness):""));
                    output.Flush();
                    if(found)return;
                }
                work=null;GC.Collect();
            }
        }
    }
}
