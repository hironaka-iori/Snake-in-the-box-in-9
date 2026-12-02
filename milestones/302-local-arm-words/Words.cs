using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

// Enumerate globally induced paths whose local equality patterns occur in the donors.
class IndependentWords
{
    class State
    {
        public string seed;
        public Dictionary<int, State> next = new Dictionary<int, State>();
        public KeyValuePair<int, State>[] moves;
    }

    static int k, limit, dimension, record;
    static string positive;
    static readonly Dictionary<string, State> states = new Dictionary<string, State>();
    static readonly ulong[] blocked = new ulong[8], near = new ulong[512];
    static readonly int[] edge = new int[513], last = new int[9];
    static readonly long[] count = new long[513];
    static readonly SortedDictionary<int, SortedSet<string>> survivors = new SortedDictionary<int, SortedSet<string>>();

    static string Normal(int[] s, int start, int length, bool reverse)
    {
        var lut = new int[9];
        var text = new char[length];
        int used = 0;
        for(int i = 0; i < length; ++i)
        {
            int a = s[reverse ? start+length-1-i : start+i];
            if(lut[a] == 0) lut[a] = ++used;
            text[i] = (char)('0'+lut[a]-1);
        }
        return new string(text);
    }

    static State Get(int[] s, int offset)
    {
        var seen = new int[9];
        var key = new char[k-1];
        for(int j=0; j<k-1; ++j)
        {
            int a=s[offset+j];
            key[j]=(char)(seen[a]==0 ? 0 : (j+1)-seen[a]);
            seen[a]=j+1;
        }
        string pattern = new string(key);
        State st;
        if(!states.TryGetValue(pattern,out st))
        {
            st=new State();
            st.seed=Normal(s,offset,k-1,false);
            states.Add(pattern,st);
        }
        return st;
    }

    static void Index(int[] s)
    {
        State left=Get(s,0);
        for(int j=k-1;j<s.Length;++j)
        {
            State right=Get(s,j-k+2);
            int lag=0;
            for(int d=1;d<k;++d) if(s[j-d]==s[j]) {lag=d;break;}
            State prior;
            if(left.next.TryGetValue(lag,out prior) && prior!=right)
                throw new Exception("Inconsistent predecessor-distance transition");
            left.next[lag]=right;
            left=right;
        }
    }

    static void Append(State next, int depth, int tip, int used, int axis)
    {
        int w=tip^(1<<axis);
        if((blocked[w>>6] & (1UL<<(w&63)))!=0) return;
        // The current tip's closed neighbourhood becomes forbidden for the next move.
        int g=tip>>6, g1=g^1,g2=g^2,g4=g^4;
        ulong bit=1UL<<(tip&63), b=blocked[g],b1=blocked[g1],b2=blocked[g2],b4=blocked[g4];
        blocked[g]=b|near[tip];blocked[g1]=b1|bit;blocked[g2]=b2|bit;blocked[g4]=b4|bit;
        edge[depth]=axis;
        int previous=last[axis];
        last[axis]=depth;
        Visit(next,depth+1,w,axis==used ? used+1 : used);
        last[axis]=previous;
        blocked[g]=b;blocked[g1]=b1;blocked[g2]=b2;blocked[g4]=b4;
    }

    static void Visit(State st, int depth, int tip, int used)
    {
        ++count[depth];
        if(depth>=record)
        {
            string f=Normal(edge,0,depth,false), r=Normal(edge,0,depth,true);
            string word=String.CompareOrdinal(f,r)<=0 ? f : r;
            survivors[depth].Add(word);
            if(depth==192 && dimension==9)
            {
                File.WriteAllText(positive,word+Environment.NewLine);
                Environment.Exit(19);
            }
        }
        if(depth==limit) return;
        foreach(var move in st.moves)
        {
            int lag=move.Key;
            if(lag!=0)
                Append(move.Value,depth,tip,used,edge[depth-lag]);
            else
                for(int a=0;a<dimension && a<=used;++a)
                    if(last[a]<=depth-k) Append(move.Value,depth,tip,used,a);
        }
    }

    static void Start(State st)
    {
        Array.Clear(blocked,0,8);
        for(int a=0;a<9;++a)last[a]=-1000;
        int tip=0,used=0;
        for(int j=0;j<k-1;++j)
        {
            int a=st.seed[j]-'0', v=tip^(1<<a);
            if((blocked[v>>6] & (1UL<<(v&63)))!=0) throw new Exception("Seed has a chord");
            int g=tip>>6;
            ulong bit=1UL<<(tip&63);
            blocked[g]|=near[tip];blocked[g^1]|=bit;blocked[g^2]|=bit;blocked[g^4]|=bit;
            last[a]=j;edge[j]=a;tip=v;used=Math.Max(used,a+1);
        }
        Visit(st,k-1,tip,used);
    }

    static void Main(string[] args)
    {
        k=int.Parse(args[1]);limit=int.Parse(args[2]);
        dimension=int.Parse(args[4]);record=int.Parse(args[5]);
        int first=int.Parse(args[6]),end=int.Parse(args[7]);
        positive=args[8];
        foreach(string line in File.ReadLines(args[0]))
        {
            var q=Array.ConvertAll(line.Split(','),int.Parse);int[] s=new int[q.Length-1];
            for(int i=0;i<s.Length;++i)
            {
                int x=q[i]^q[i+1];if(x==0 || (x&(x-1))!=0)throw new Exception("Invalid donor edge");
                int a=0;while((1<<a)!=x)++a;s[i]=a;
            }
            Index(s);Array.Reverse(s);Index(s);
        }
        for(int v=0;v<512;++v)
        {
            int low=v&63;ulong mask=1UL<<low;
            for(int j=0;j<6;++j)mask|=1UL<<(low^(1<<j));
            near[v]=mask;
        }
        foreach(State st in states.Values) st.moves=st.next.ToArray();
        for(int d=record;d<=limit;++d)survivors[d]=new SortedSet<string>(StringComparer.Ordinal);
        var roots=states.Values.OrderBy(st=>st.seed,StringComparer.Ordinal).ToArray();
        for(int i=first;i<Math.Min(end,roots.Length);++i)Start(roots[i]);
        using(var output=new StreamWriter(args[3]))
        {
            output.WriteLine("STATES "+states.Count);
            output.WriteLine("FACTORS "+states.Values.Sum(st=>st.moves.Length));
            output.WriteLine("COUNTS "+String.Join(",",count.Take(limit+1)));
            foreach(var row in survivors) foreach(string w in row.Value)
                output.WriteLine(row.Key+" "+w);
        }
    }
}
