using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

// Replay directly from donor vertices, indexing available sites by their
// distance from the root and their membership of each coordinate half.
class Replay {
    static int n, size;
    static readonly int[] weight=new int[512], chosen=new int[9], placedBit=new int[9];
    static readonly int[] options=new int[9];
    static readonly HashSet<string> shapes=new HashSet<string>();
    static long pairs, shellPass, candidates, nodes, placements;
    static StreamWriter log, words;
    static int least, target;
    struct Bands {
        ulong low; int last;
        public void Add(int d){
            if(d==9)last++;else low+=1UL<<(8*(d-1));
        }
        public bool Fits(Bands room){
            const ulong guard=0x8080808080808080UL;
            return last<=room.last && ((((room.low|guard)-low)&guard)==guard);
        }
    }
    static string Normal(int[] path,int start,int end) {
        int[] used=new int[n];int count=0,step=end>start?1:-1;
        var word=new char[Math.Abs(end-start)];
        for(int i=start,k=0;i!=end;i+=step,++k) {
            int axis=0;
            while((1<<axis)!=(path[i]^path[i+step]))++axis;
            if(used[axis]==0)used[axis]=++count;
            word[k]=(char)(47+used[axis]);
        }
        return new string(word);
    }
    class Arm {
        public int[] p;
        public bool[] taboo;
        public int rank;
        public Bands demand, room;
        public Bands[] occupied,free;
        public Arm(string w) {
            int v=0, i=0;p=new int[w.Length+1];
            foreach(char c in w){int a=c-'0';v^=1<<a;p[++i]=v;rank=Math.Max(rank,a+1);}
            taboo=new bool[size];
            foreach(int u in p){taboo[u]=true;if(u!=0)for(int j=0;j<n;j++)taboo[u^(1<<j)]=true;}
            occupied=new Bands[2*n];free=new Bands[2*n];
            for(int j=1;j<p.Length;j++){int u=p[j];demand.Add(weight[u]);AddTo(occupied,u);}
            for(int u=1;u<size;u++)if(!taboo[u]){room.Add(weight[u]);AddTo(free,u);}
        }
        void AddTo(Bands[] bins,int u) {
            for(int j=0;j<n;j++)bins[2*j+((u>>j)&1)].Add(weight[u]);
        }
    }
    static Arm[] Bank(int[][] paths,int length){
        var all=new HashSet<string>();
        foreach(var q in paths)
            for(int i=0;i+length<q.Length;i++){
                all.Add(Normal(q,i,i+length));all.Add(Normal(q,i+length,i));
            }
        return all.OrderBy(w=>w,StringComparer.Ordinal).Select(w=>new Arm(w)).ToArray();
    }
    static int Image(int u){
        int image=0;for(int i=0;u!=0;u>>=1,++i)if((u&1)!=0)image|=placedBit[i];
        return image;
    }
    static void Place(Arm a,Arm b,int depth,int assigned,int used) {
        nodes++;
        if(depth==b.rank){
            placements++;
            var q=a.p.Reverse().Concat(b.p.Skip(1).Select(Image)).ToArray();
            string f=Normal(q,0,target),r=Normal(q,target,0);
            string key=String.CompareOrdinal(f,r)<0?f:r;
            if(shapes.Add(key)) {
                words.WriteLine(least+" "+key+" "+String.Join(",",q));words.Flush();
            }
            return;
        }
        int y=chosen[depth], after=assigned|(1<<y);
        for(int z=0;z<n;z++)if((options[y]&(1<<z))!=0 && (used&(1<<z))==0){
            placedBit[y]=1<<z;
            bool fits=true;
            foreach(int v in b.p)if((v&(1<<y))!=0 && (v&~after)==0 && a.taboo[Image(v)]){fits=false;break;}
            if(fits)Place(a,b,depth+1,after,used|(1<<z));
        }
    }
    static void Join(Arm a,Arm b){
        ++pairs;
        if(!a.demand.Fits(b.room) || !b.demand.Fits(a.room))return;
        ++shellPass;
        for(int y=0;y<b.rank;y++){
            int mask=0;
            for(int z=0;z<n;z++){
                if(b.occupied[2*y].Fits(a.free[2*z]) && b.occupied[2*y+1].Fits(a.free[2*z+1])
                   && a.occupied[2*z].Fits(b.free[2*y]) && a.occupied[2*z+1].Fits(b.free[2*y+1]))mask|=1<<z;
            }
            if(mask==0)return;
            options[y]=mask;
            int j=y;while(j>0 && weight[options[chosen[j-1]]]>weight[mask]){chosen[j]=chosen[j-1];--j;}
            chosen[j]=y;
        }
        ++candidates;Place(a,b,0,0,0);
    }
    static void Main(string[] args) {
        n=int.Parse(args[1]);size=1<<n;target=int.Parse(args[2]);
        int start=int.Parse(args[3]),end=int.Parse(args[4]);
        var paths=File.ReadAllLines(args[0]).Select(s=>Array.ConvertAll(s.Split(','),int.Parse)).ToArray();
        for(int i=1;i<size;i++)weight[i]=weight[i>>1]+(i&1);
        using(log=new StreamWriter(args[5])) using(words=new StreamWriter(args[6])){
            for(least=start;least<=end;least++){
                var a=Bank(paths,least);var b=target==2*least?a:Bank(paths,target-least);
                pairs=0;shellPass=0;candidates=0;nodes=0;placements=0;shapes.Clear();
                for(int i=0;i<a.Length;i++)for(int j=a==b?i:0;j<b.Length;j++)Join(b[j],a[i]);
                log.WriteLine(String.Join(" ",new long[]{least,a.Length,b.Length,pairs,shellPass,candidates,nodes,placements,shapes.Count}));
                log.Flush();
                if(n==9 && target>=192 && placements>0)return;
            }
        }
    }
}
