using System;
using System.IO;
using System.Collections.Generic;

class Footprints
{
    class Forest
    {
        public int Id, Singletons;
        public int[] Sites, Tips, Ends;
        public bool[] Occupied = new bool[256];
        public ulong[] Hist = new ulong[256];
    }
    struct Foot
    {
        public Forest F;
        public int Omit1, Omit2;
        public Foot(Forest f,int a,int b) { F=f; Omit1=a; Omit2=b; }
        public bool Kept(int v) { return v!=Omit1 && v!=Omit2; }
        public ulong Row(int v)
        {
            ulong h=F.Hist[v];
            if(Omit1>=0) h-=Shell[v^Omit1];
            if(Omit2>=0) h-=Shell[v^Omit2];
            return h;
        }
    }
    struct Key : IEquatable<Key>
    {
        public ulong A,B;
        public int Count;
        public bool Equals(Key k) { return A==k.A && B==k.B && Count==k.Count; }
        public override bool Equals(object k) { return k is Key && Equals((Key)k); }
        public override int GetHashCode() { return (int)(A^(A>>32)^B^(B>>32)^(uint)Count); }
    }
    static ulong Mix(ulong x)
    {
        x^=x>>30; x*=0xbf58476d1ce4e5b9UL;
        x^=x>>27; x*=0x94d049bb133111ebUL;
        return x^(x>>31);
    }
    static Key Signature(Foot p)
    {
        var k=new Key();
        foreach(int v in p.F.Tips) if(p.Kept(v))
        {
            ulong h=Mix(p.Row(v)+1);
            k.A+=h; k.B+=h*h; k.Count++;
        }
        return k;
    }
    static List<Forest> Forests=new List<Forest>();
    static List<int[]> Trie=new List<int[]>();
    static List<byte[]> Maps=new List<byte[]>();
    static List<int[]> Orders=new List<int[]>();
    static int[] Pop=new int[256];
    static ulong[] Shell=new ulong[256];
    static int Threshold;
    static bool Classify;
    static long Footprints0, Footprints1, Footprints2, BucketPairs, FullMaps, MatchedFeet, ExactContacts, Solutions;
    static HashSet<int> Pairs=new HashSet<int>();
    class Shape
    {
        public long Count;
        public string Record;
    }
    static Dictionary<string,Shape> Shapes=new Dictionary<string,Shape>();
    static StreamWriter Output;

    static string NormalWord(List<int> walk,bool reverse)
    {
        char[] word=new char[walk.Count-1];
        int[] labels=new int[9];
        int next=1;
        for(int i=0;i<word.Length;i++)
        {
            int j=reverse?word.Length-1-i:i;
            int bit=walk[j]^walk[j+1],axis=0;
            while((bit>>axis)!=1) axis++;
            if(labels[axis]==0) labels[axis]=next++;
            word[i]=(char)('0'+labels[axis]-1);
        }
        return new string(word);
    }

    static int BuildTrie(int[] order,int depth,int unused)
    {
        if(depth==8)
        {
            byte[] image=new byte[256];
            for(int j=0;j<8;j++)
                for(int v=0;v<(1<<j);v++) image[v|(1<<j)]=(byte)(image[v]|(1<<order[j]));
            int id=Maps.Count;
            Maps.Add(image); Orders.Add((int[])order.Clone());
            return ~id;
        }
        int[] children=new int[8];
        int node=Trie.Count; Trie.Add(children);
        for(int j=0;j<8;j++) if((unused&(1<<j))!=0)
        {
            order[depth]=j;
            children[j]=BuildTrie(order,depth+1,unused^(1<<j));
        }
        return node;
    }
    static void ReadForests(string path)
    {
        foreach(string line in File.ReadLines(path))
        {
            var f=new Forest();
            f.Sites=Array.ConvertAll(line.Split(','),int.Parse);
            f.Id=Forests.Count;
            foreach(int v in f.Sites) f.Occupied[v]=true;
            var all=new List<int>(); var ends=new List<int>();
            foreach(int v in f.Sites)
            {
                int degree=0;
                for(int j=0;j<8;j++) if(f.Occupied[v^(1<<j)]) degree++;
                if(degree>2) throw new Exception("Input is not a path forest");
                if(degree<2) all.Add(v);
                if(degree==1) ends.Add(v);
                if(degree==0) f.Singletons++;
            }
            f.Tips=all.ToArray(); f.Ends=ends.ToArray();
            foreach(int v in f.Tips) foreach(int w in f.Tips) f.Hist[v]+=Shell[v^w];
            Forests.Add(f);
        }
    }
    static IEnumerable<Foot> Choices(Forest f,int endpoints)
    {
        int omit=endpoints-f.Singletons;
        if(omit==0) yield return new Foot(f,-1,-1);
        if(omit==1) foreach(int a in f.Ends) yield return new Foot(f,a,-1);
        if(omit==2) for(int i=0;i<f.Ends.Length;i++) for(int j=i+1;j<f.Ends.Length;j++)
            yield return new Foot(f,f.Ends[i],f.Ends[j]);
    }
    static Dictionary<Key,List<Foot>> Index(int h)
    {
        var result=new Dictionary<Key,List<Foot>>();
        foreach(var f in Forests) foreach(var p in Choices(f,h))
        {
            if(h==0) Footprints0++; else Footprints1++;
            Key k=Signature(p);
            List<Foot> bucket;
            if(!result.TryGetValue(k,out bucket)) result[k]=bucket=new List<Foot>();
            bucket.Add(p);
        }
        return result;
    }

    class Align
    {
        public Foot From, To;
        public int[] Source;
        public bool[] Target = new bool[256];
        public int Origin, Image;
        public int[] Allowed=new int[8];
        public void Visit(int node,int depth,int used)
        {
            if(node<0) { Placement(~node); return; }
            int choices=Allowed[depth]&~used;
            for(int j=0;j<8;j++) if((choices&(1<<j))!=0)
                Visit(Trie[node][j],depth+1,used|(1<<j));
        }
        void Placement(int index)
        {
            FullMaps++;
            var table=Maps[index];
            int shift=Image^table[Origin];
            foreach(int v in Source) if(!Target[shift^table[v]]) return;
            MatchedFeet++;
            foreach(int v in From.F.Sites)
            {
                int mapped=shift^table[v];
                if(To.F.Occupied[mapped] && !Target[mapped]) return;
            }
            ExactContacts++;
            bool[] occupied=new bool[512];
            foreach(int v in From.F.Sites) occupied[256+(shift^table[v])]=true;
            foreach(int v in To.F.Sites) occupied[v]=true;
            int start=-1, ends=0;
            for(int v=0;v<512;v++) if(occupied[v])
            {
                int degree=0;
                for(int j=0;j<9;j++) if(occupied[v^(1<<j)]) degree++;
                if(degree==1) { ends++; start=v; }
                else if(degree!=2) return;
            }
            if(ends!=2) return;
            var walk=new List<int>();
            int at=start, last=-1;
            while(at>=0)
            {
                walk.Add(at);
                int next=-1;
                for(int j=0;j<9;j++) { int u=at^(1<<j); if(u!=last && occupied[u]) { next=u; break; } }
                last=at; at=next;
            }
            if(walk.Count!=From.F.Sites.Length+To.F.Sites.Length) return;
            Solutions++;
            int lo=Math.Min(From.F.Id,To.F.Id),hi=Math.Max(From.F.Id,To.F.Id);
            bool firstPair=Pairs.Add(lo*Forests.Count+hi);
            string code=null; Shape shape=null;
            if(Classify)
            {
                string a=NormalWord(walk,false),b=NormalWord(walk,true);
                code=string.CompareOrdinal(a,b)<=0?a:b;
                if(Shapes.TryGetValue(code,out shape)) { shape.Count++; return; }
            }
            if(Classify || firstPair)
            {
                string record="{\"from\":"+From.F.Id+",\"to\":"+To.F.Id+",\"xor\":"+shift+
                    ",\"axes\":["+string.Join(",",Orders[index])+"],\"path\":["+string.Join(",",walk)+"]";
                if(Classify) Shapes[code]=new Shape{Count=1,Record=record};
                else Output.WriteLine(record+"}");
            }
        }
        public void Run()
        {
            var list=new List<int>();
            foreach(int v in From.F.Tips) if(From.Kept(v)) list.Add(v);
            Source=list.ToArray();
            list.Clear();
            foreach(int v in To.F.Tips) if(To.Kept(v)) { Target[v]=true; list.Add(v); }
            if(Source.Length!=list.Count || Source.Length==0) return;
            int rarity=int.MaxValue;
            foreach(int v in Source)
            {
                int n=0; ulong h=From.Row(v);
                foreach(int w in list) if(To.Row(w)==h) n++;
                if(n==0) return;
                if(n<rarity) { rarity=n; Origin=v; }
            }
            var cols=Columns(Source,Origin);
            foreach(int w in list) if(To.Row(w)==From.Row(Origin))
            {
                Image=w;
                var other=Columns(list,w);
                bool possible=true;
                for(int j=0;j<8;j++)
                {
                    Allowed[j]=0;
                    for(int k=0;k<8;k++) if(cols[j]==other[k]) Allowed[j]|=1<<k;
                    if(Allowed[j]==0) possible=false;
                }
                if(possible) Visit(0,0,0);
            }
        }
    }
    static ulong[] Columns(IEnumerable<int> points,int anchor)
    {
        var result=new ulong[8];
        foreach(int u in points)
        {
            int delta=u^anchor;
            for(int j=0;j<8;j++) if((delta&(1<<j))!=0) result[j]+=Shell[delta];
        }
        return result;
    }
    static void Compare(Foot source,List<Foot> bucket,bool sameHeight)
    {
        foreach(Foot target in bucket)
        {
            if(sameHeight && target.F.Id>source.F.Id) continue;
            if(target.F.Sites.Length+source.F.Sites.Length-1<Threshold) continue;
            BucketPairs++;
            new Align{From=source,To=target}.Run();
        }
    }
    static void Main(string[] args)
    {
        Threshold=int.Parse(args[1]);
        Classify=args.Length>5 && args[5]=="census";
        for(int v=1;v<256;v++)
        {
            Pop[v]=1+Pop[v&(v-1)];
            Shell[v]=1UL<<(7*(Pop[v]-1));
        }
        BuildTrie(new int[8],0,255);
        ReadForests(args[0]);
        int first=int.Parse(args[3]),last=Math.Min(Forests.Count,first+int.Parse(args[4]));
        using(Output=new StreamWriter(args[2]))
        {
            var zero=Index(0); var one=Index(1);
            for(int id=first;id<last;id++)
            {
                Forest f=Forests[id];
                foreach(Foot opt in Choices(f,1)) Compare(opt,one[Signature(opt)],true);
                foreach(Foot opt in Choices(f,2))
                {
                    Footprints2++;
                    List<Foot> bucket;
                    if(zero.TryGetValue(Signature(opt),out bucket)) Compare(opt,bucket,false);
                }
            }
            if(Classify) foreach(var e in Shapes)
                Output.WriteLine(e.Value.Record+",\"normal_word\":\""+e.Key+"\",\"count\":"+e.Value.Count+"}");
            Output.WriteLine("{\"first\":"+first+",\"last_exclusive\":"+last+",\"threshold\":"+Threshold+
                ",\"forests\":"+Forests.Count+",\"h0\":"+Footprints0+",\"h1\":"+Footprints1+
                ",\"h2\":"+Footprints2+",\"histogram_pairs\":"+BucketPairs+",\"candidate_maps\":"+FullMaps+
                ",\"matched_footprints\":"+MatchedFeet+",\"exact_contacts\":"+ExactContacts+
                ",\"solutions\":"+Solutions+",\"successful_pairs\":"+Pairs.Count+"}");
        }
    }
}
