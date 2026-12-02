using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

// Each state records an oriented overlap up to coordinate renaming.
class Stitched {
    class State {
        public int Rank;
        public List<Transition> Choices = new List<Transition>();
    }
    class Transition {
        public int Symbol;
        public State Next;
        public int[] EarlierLabels;
    }
    static Dictionary<string,State> states = new Dictionary<string,State>();
    static List<string> starts = new List<string>();
    static List<string> seedGuides = new List<string>();
    static int patternEdges, orderSeed;
    static HashSet<string> emitted = new HashSet<string>();
    static bool[] used = new bool[512];
    static int[] contacts = new int[512], vertices = new int[513], moves = new int[512];
    static int[,] local = new int[513,9];
    static long[] histogram = new long[513];
    static long visits, rootVisits, globalCap, rootCap;
    static int target, record, rootMax, rootIndex;
    static string donor;
    static bool witness;
    static StreamWriter output;

    static string Normal(string w, out int[] labelToAxis) {
        var map = new Dictionary<char,char>();
        var labels = new List<int>();
        var a = new char[w.Length];
        for(int i=0;i<w.Length;i++) {
            char axis=w[i],label;
            if(!map.TryGetValue(axis,out label)) {
                label=(char)('0'+map.Count);map.Add(axis,label);labels.Add(axis-'0');
            }
            a[i]=label;
        }
        labelToAxis=labels.ToArray();
        return new string(a);
    }
    static State GetState(string word) {
        State s;
        if(!states.TryGetValue(word,out s)) {
            s=new State{Rank=word.Distinct().Count()};
            states.Add(word,s);
        }
        return s;
    }
    static void ReadPatterns(string file) {
        foreach(string w in File.ReadLines(file)) {
            if(patternEdges==0)patternEdges=w.Length;
            if(w.Length!=patternEdges)throw new Exception("Mixed pattern lengths");
            int[] old;
            if(Normal(w,out old)!=w)throw new Exception("Invalid directed pattern");
            State prefix=GetState(w.Substring(0,w.Length-1));
            string suffix=Normal(w.Substring(1),out old);
            int label=w[w.Length-1]-'0';
            if(prefix.Choices.Any(t=>t.Symbol==label))throw new Exception("Duplicate pattern");
            prefix.Choices.Add(new Transition{Symbol=label,Next=GetState(suffix),EarlierLabels=old});
            starts.Add(w);
        }
    }
    static void Include(int vertex,int delta) {
        used[vertex]=delta==1;
        for(int j=0;j<9;j++)contacts[vertex^(1<<j)]+=delta;
    }
    static void Emit(int edges) {
        char[] symbols=new char[edges];
        for(int i=0;i<edges;i++)symbols[i]=(char)('0'+moves[i]);
        string forward=new string(symbols);
        Array.Reverse(symbols);
        int[] ignored;
        string reverse=Normal(new string(symbols),out ignored);
        string key=String.CompareOrdinal(forward,reverse)<=0?forward:reverse;
        if(emitted.Add(key))output.WriteLine("PATH "+rootIndex+" "+forward);
    }
    static bool Grow(int edges, State state,int rank,bool followsDonor) {
        if((globalCap>0 && visits>=globalCap) || (rootCap>0 && rootVisits>=rootCap))return false;
        ++visits;++rootVisits;++histogram[edges];rootMax=Math.Max(rootMax,edges);
        if(edges>=record)Emit(edges);
        if(edges==target) {witness=true;return false;}
        int active=0;
        for(int s=0;s<state.Rank;s++)active|=1<<local[edges,s];
        int preferred=followsDonor && edges<donor.Length?donor[edges]-'0':-1;
        // Prefer the measured donor continuation when it exists, then exhaust all others.
        for(int pass=preferred<0?1:0;pass<=1;pass++)
            foreach(Transition t in state.Choices) {
                int available=t.Symbol<state.Rank?1<<local[edges,t.Symbol]:
                    ((1<<Math.Min(9,rank+1))-1)&~active;
                if(preferred>=0)available&=pass==0?1<<preferred:~(1<<preferred);
                int offset=orderSeed==0?0:(int)((uint)(orderSeed+17*edges+31*rootIndex)%9);
                for(int o=0;o<9;o++) {
                    int j=orderSeed==0?o:(o+offset)%9;
                    if((available&(1<<j))==0)continue;
                    int v=vertices[edges]^(1<<j);
                    if(used[v] || contacts[v]!=1)continue;
                    for(int a=0;a<t.EarlierLabels.Length;a++) {
                        int b=t.EarlierLabels[a];
                        local[edges+1,a]=b<state.Rank?local[edges,b]:j;
                    }
                    moves[edges]=j;vertices[edges+1]=v;Include(v,1);
                    bool done=Grow(edges+1,t.Next,Math.Max(rank,j+1),followsDonor&&j==preferred);
                    Include(v,-1);
                    if(!done)return false;
                }
            }
        return true;
    }
    static void Main(string[] args) {
        ReadPatterns(args[0]);donor=File.ReadAllText(args[1]).Trim();
        if(args.Length>9){
            starts.Clear();
            foreach(string line in File.ReadLines(args[9])){
                string[] fields=line.Split(' ');starts.Add(fields[0]);
                seedGuides.Add(fields.Length>1?fields[1]:"");
            }
            orderSeed=int.Parse(args[10]);
            if(orderSeed!=0){
                var rng=new Random(orderSeed);
                foreach(string key in states.Keys.OrderBy(k=>k,StringComparer.Ordinal)){
                    var choices=states[key].Choices;
                    for(int n=choices.Count-1;n>0;n--){
                        int i=rng.Next(n+1);Transition t=choices[i];choices[i]=choices[n];choices[n]=t;
                    }
                }
            }
        }
        int first=int.Parse(args[3]),end=Math.Min(int.Parse(args[4]),starts.Count);
        target=int.Parse(args[5]);record=int.Parse(args[6]);
        globalCap=long.Parse(args[7]);rootCap=long.Parse(args[8]);
        using(output=new StreamWriter(args[2])) {
            for(rootIndex=first;rootIndex<end;rootIndex++) {
                if(globalCap>0 && visits>=globalCap)break;
                string w=starts[rootIndex];int k=w.Length;
                if(seedGuides.Count!=0)donor=seedGuides[rootIndex];
                Array.Clear(used,0,used.Length);Array.Clear(contacts,0,contacts.Length);
                vertices[0]=0;Include(0,1);
                for(int i=0;i<k;i++) {
                    moves[i]=w[i]-'0';vertices[i+1]=vertices[i]^(1<<moves[i]);
                    if(used[vertices[i+1]]||contacts[vertices[i+1]]!=1)throw new Exception("Invalid root");
                    Include(vertices[i+1],1);
                }
                int[] axes;string suffix=Normal(w.Substring(k-patternEdges+1),out axes);
                if(!states.ContainsKey(suffix))throw new Exception("Seed outside the pattern language");
                for(int i=0;i<axes.Length;i++)local[k,i]=axes[i];
                rootVisits=0;rootMax=k;
                bool done=Grow(k,states[suffix],w.Distinct().Count(),donor.StartsWith(w,StringComparison.Ordinal));
                output.WriteLine("ROOT "+rootIndex+" "+rootVisits+" "+rootMax+" "+(done?"complete":"partial"));
                if(witness)break;
            }
            output.WriteLine("VISITS "+visits);
            for(int i=0;i<=target;i++)if(histogram[i]>0)output.WriteLine("COUNT "+i+" "+histogram[i]);
        }
    }
}
