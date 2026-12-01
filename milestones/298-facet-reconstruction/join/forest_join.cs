using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

class ForestJoin {
    class Forest {
        public int id; public int[] sites, tips, contacts; public bool[] seen;
        public int singles;
        public Forest(int index,int[] points) {
            id=index;sites=points;seen=new bool[n];foreach(int v in sites)seen[v]=true;
            var ends=new List<int>();var all=new List<int>();
            foreach(int v in sites){
                int degree=0;for(int j=0;j<d;j++)if(seen[v^(1<<j)])degree++;
                if(degree>2)throw new Exception("Invalid forest");
                if(degree==0)singles++;
                if(degree==1)ends.Add(v);
                if(degree<2)all.Add(v);
            }
            tips=ends.ToArray();contacts=all.ToArray();
        }
    }
    class Variant {
        public Forest forest; public int[] ports; public int e,serial;
        public ulong key;
        public Variant(Forest f,int endpoints,int omit,int omit2,ulong signature) {
            forest=f;e=endpoints;ports=f.contacts.Where(v=>v!=omit && v!=omit2).ToArray();
            key=signature;serial=sequence++;
        }
    }
    static int n,d,minimum,sequence,stop,novelThreshold;
    static int[] pop;static ulong[] salt;
    static Dictionary<int,byte[]> permutations=new Dictionary<int,byte[]>();
    static List<Forest> banks=new List<Forest>();
    static long proposed,pointMaps,affines,intersections,successes;
    static int nearLimit=-1;
    static bool census;static HashSet<string> shapes=new HashSet<string>();
    static HashSet<string> known;static int harvest,harvested;
    static long[] badCount=new long[257], chainCount=new long[257];
    static int[] saved=new int[257];
    static int best=0;
    static string Word(List<int> path,bool reverse) {
        var labels=new char[512];var word=new char[path.Count-1];char next='0';
        for(int j=0;j<word.Length;j++){
            int i=reverse?word.Length-1-j:j,move=path[i]^path[i+1];
            if(labels[move]==0)labels[move]=next++;
            word[j]=labels[move];
        }
        return new string(word);
    }
    static void Perm(int depth,int mask,int code,byte[] g) {
        if(depth==d){permutations[code]=(byte[])g.Clone();return;}
        for(int b=0;b<d;b++)if((mask&(1<<b))==0){
            int half=1<<depth;
            for(int u=0;u<half;u++)g[half+u]=(byte)(g[u]^(1<<b));
            Perm(depth+1,mask|(1<<b),(code<<3)|b,g);
        }
    }
    static IEnumerable<Variant> Variants(Forest f,int e) {
        int k=e-f.singles;if(k<0 || k>f.tips.Length)yield break;
        ulong key=(ulong)f.contacts.Length*1139;
        var contribution=new ulong[n];
        for(int i=0;i<f.contacts.Length;i++)for(int j=0;j<i;j++) {
            int u=f.contacts[i],v=f.contacts[j];ulong w=salt[pop[u^v]];
            key+=w;contribution[u]+=w;contribution[v]+=w;
        }
        if(k==0){yield return new Variant(f,e,-1,-1,key);yield break;}
        foreach(int u in f.tips){
            ulong next=key-1139-contribution[u];
            if(k==1)yield return new Variant(f,e,u,-1,next);
            else foreach(int v in f.tips)if(v>u)
                yield return new Variant(f,e,u,v,next-1139-contribution[v]+salt[pop[u^v]]);
        }
    }
    static ulong[] Columns(int[] ports,int anchor,out ulong row) {
        var column=new ulong[d];row=0;
        foreach(int v in ports){
            int x=v^anchor;ulong w=salt[pop[x]];row+=w;
            for(int a=0;a<d;a++)if((x&(1<<a))!=0)column[a]+=w;
        }
        return column;
    }
    static bool Visit(Variant left,Variant right,int u,int v,int[] candidates,int j,int used,int code,
                      bool[] permitted) {
        if(j<d){
            int avail=candidates[j]&~used;
            for(int b=0;b<d;b++)if((avail&(1<<b))!=0 && Visit(left,right,u,v,candidates,j+1,
                used|(1<<b),(code<<3)|b,permitted))return true;
            return false;
        }
        var g=permutations[code];int shift=v^g[u];
        foreach(int w in left.ports)if(!permitted[shift^g[w]])return false;
        affines++;
        int bad=0;
        foreach(int w in left.forest.sites){int y=g[w]^shift;if(right.forest.seen[y] && !permitted[y]){
            bad++;if(nearLimit<0)return false;
        }}
        if(nearLimit>=0){badCount[bad]++;if(bad>nearLimit)return false;}
        if(bad==0)intersections++;
        var on=new bool[2*n];
        foreach(int w in left.forest.sites)on[g[w]^shift]=true;
        foreach(int w in right.forest.sites)on[w+n]=true;
        int first=-1;
        for(int w=0;w<on.Length;w++)if(on[w]){
            int deg=0;for(int b=0;b<=d;b++)if((b<d || permitted[w&(n-1)]) && on[w^(1<<b)])deg++;
            if(deg<1 || deg>2)return false;
            if(deg==1)first=w;
        }
        if(first<0)return false;
        var path=new List<int>();int prev=-1;
        while(first>=0){
            path.Add(first);int next=-1;
            for(int b=0;b<=d;b++){int z=first^(1<<b);if((b<d || permitted[first&(n-1)]) && z!=prev && on[z]){next=z;break;}}
            prev=first;first=next;
        }
        if(path.Count!=left.forest.sites.Length+right.forest.sites.Length)return false;
        if(nearLimit>=0){
            chainCount[bad]++;
            if(bad>0 && saved[bad]++<512)Console.WriteLine("NEAR "+bad+" "+left.forest.id+" "+right.forest.id+" "+code+" "+shift+" "+string.Join(",",path));
        }
        if(bad>0)return false;
        successes++;int length=path.Count-1;
        if(harvest>0 && length<192){
            string a=Word(path,false),b=Word(path,true);string key=string.CompareOrdinal(a,b)<=0?a:b;
            if(known.Contains(key) || !shapes.Add(key))return false;
            best=Math.Max(best,length);
            Console.WriteLine("PATH "+left.forest.id+" "+right.forest.id+" "+code+" "+shift+" "+string.Join(",",path));
            Console.Out.Flush();return ++harvested>=harvest;
        }
        bool emit=length>best;
        if(census){
            string f=Word(path,false),r=Word(path,true);emit=shapes.Add(string.CompareOrdinal(f,r)<=0?f:r);
        }
        if(emit){
            best=Math.Max(best,length);Console.WriteLine("PATH "+left.forest.id+" "+right.forest.id+" "+code+" "+shift+" "+string.Join(",",path));
            Console.Out.Flush();
        }
        return length>=stop;
    }
    static bool Join(Variant a,Variant b){
        if(a.forest.id<novelThreshold && b.forest.id<novelThreshold)return false;
        if(a.forest.sites.Length+b.forest.sites.Length<minimum+1 || a.ports.Length!=b.ports.Length || a.ports.Length==0)return false;
        proposed++;
        int u=a.ports[0];ulong profile;
        ulong[] src=Columns(a.ports,u,out profile);var permitted=new bool[n];foreach(int w in b.ports)permitted[w]=true;
        foreach(int v in b.ports){
            ulong other;ulong[] dst=Columns(b.ports,v,out other);if(profile!=other)continue;
            var options=new int[d];
            for(int j=0;j<d;j++)for(int k=0;k<d;k++)if(src[j]==dst[k])options[j]|=1<<k;
            if(options.Any(x=>x==0))continue;
            pointMaps++;
            if(Visit(a,b,u,v,options,0,0,0,permitted))return true;
        }
        return false;
    }
    static void Main(string[] args){
        d=int.Parse(args[1]);minimum=int.Parse(args[2]);stop=int.Parse(args[3]);n=1<<d;
        if(args.Length>4)nearLimit=int.Parse(args[4]);
        census=args.Length>5 && args[5]=="census";
        novelThreshold=args.Length>6?int.Parse(args[6]):0;
        if(args.Length>8){harvest=int.Parse(args[7]);if(harvest>0)known=new HashSet<string>(File.ReadLines(args[8]));}
        int firstId=args.Length>9?int.Parse(args[9]):0;
        int lastId=args.Length>10?int.Parse(args[10]):int.MaxValue;
        pop=new int[n];for(int v=1;v<n;v++)pop[v]=pop[v>>1]+(v&1);
        salt=new ulong[d+1];ulong x=734719;for(int j=0;j<=d;j++){x^=x<<13;x^=x>>7;x^=x<<17;salt[j]=x;}
        Perm(0,0,0,new byte[n]);
        foreach(var line in File.ReadLines(args[0])){
            int[] values=Array.ConvertAll(line.Split(' '),int.Parse);
            banks.Add(new Forest(values[0],values.Skip(1).ToArray()));
        }
        // Cases with two endpoints in one facet are oriented towards the zero-endpoint facet.
        // Cases with one on each side are symmetric, so process a pair only once.
        foreach(int e in new int[]{0,1}){
            var table=new Dictionary<ulong,List<Variant>>();
            foreach(var f in banks)foreach(var a in Variants(f,e)){
                if(a.ports.Length==0)continue;
                List<Variant> list;if(!table.TryGetValue(a.key,out list))table[a.key]=list=new List<Variant>();
                list.Add(a);
            }
            foreach(var f in banks)if(f.id>=firstId && f.id<lastId)foreach(var b in Variants(f,2-e)){
                List<Variant> group;if(!table.TryGetValue(b.key,out group))continue;
                foreach(var a in group)if((e==0 || a.forest.id<=b.forest.id) && Join(b,a)){
                    Console.WriteLine("STOP "+best);return;
                }
            }
            Console.WriteLine("PART "+e+" "+proposed+" "+pointMaps+" "+affines+" "+intersections+" "+successes);Console.Out.Flush();
        }
        if(nearLimit>=0)Console.WriteLine("COUNTS "+string.Join(",",badCount)+" "+string.Join(",",chainCount));
        Console.WriteLine("DONE "+best);
    }
}
