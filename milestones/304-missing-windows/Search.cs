using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

// First reach a recorded k-edge window. Continue to its right, counting every
// missing window. Any initial missing windows can be restored at the left end.
class Search {
    class State {
        public string word;
        public Move[] moves;
    }
    class Move {
        public int lag;
        public bool known;
        public State suffix;
    }
    static readonly Dictionary<string,State> states=new Dictionary<string,State>();
    static readonly SortedSet<string> windows=new SortedSet<string>(StringComparer.Ordinal);
    static readonly HashSet<string> found=new HashSet<string>();
    static readonly long[] levels=new long[513], visitsByCost=new long[256];
    static readonly int[] steps=new int[513], sites=new int[513], last=new int[9];
    static readonly int[] contacts=new int[512];
    static readonly bool[] occupied=new bool[512];
    static int dim,k,budget,target,saveFrom,rootId,rootsDone,minCost,firstRoot,lastRoot;
    static long nodes,limit,leftNodes;
    static bool halt;
    static StreamWriter output;

    static string Canon(string word) {
        int[] labels=new int[9];int rank=0;char[] result=new char[word.Length];
        for(int i=0;i<word.Length;i++){
            int axis=word[i]-'0';if(labels[axis]==0)labels[axis]=++rank;
            result[i]=(char)('0'+labels[axis]-1);
        }
        return new string(result);
    }
    static void Build(string[] donors) {
        foreach(string source in donors)foreach(string w in new[]{source,new string(source.Reverse().ToArray())})
            for(int i=0;i+k<=w.Length;i++)windows.Add(Canon(w.Substring(i,k)));
        // Every proper factor, including terminal donor segments, can participate
        // in regaining a recorded window after a missing transition.
        foreach(string w in windows)
            for(int i=0;i<k;i++)
                for(int j=0;j+i<=k;j++) {
                    string sub=Canon(w.Substring(j,i));
                    if(!states.ContainsKey(sub))states.Add(sub,new State{word=sub});
                }
        foreach(State s in states.Values) {
            int rank=s.word.Distinct().Count();
            var moves=new List<Move>();
            for(int a=0;a<=Math.Min(dim-1,rank);a++) {
                char c=(char)('0'+a);string ext=s.word+c;bool known=windows.Contains(ext);
                int previous=s.word.LastIndexOf(c);
                int lag=previous<0 ? 0 : s.word.Length-previous;
                State next=null;
                for(int j=ext.Length>=k?1:0;j<=ext.Length;j++)
                    if(states.TryGetValue(Canon(ext.Substring(j)),out next))break;
                moves.Add(new Move{lag=lag,known=known,suffix=next});
            }
            s.moves=moves.OrderByDescending(v=>v.known).ThenByDescending(v=>v.suffix.word.Length).ToArray();
        }
    }
    static void Mark(int v,bool on) {
        occupied[v]=on;
        for(int a=0;a<dim;a++)contacts[v^(1<<a)]+=on?1:-1;
    }
    static void Emit(int start,int end,int cost) {
        var word=new char[end-start];
        for(int i=start;i<end;i++)word[i-start]=(char)('0'+steps[i+budget]);
        string raw=new string(word),f=Canon(raw),r=Canon(new string(word.Reverse().ToArray()));
        string key=String.CompareOrdinal(f,r)<=0?f:r;
        if(found.Add(key)) {output.WriteLine("PATH "+cost+" "+rootId+" "+f);output.Flush();}
        if(end-start==target){minCost=cost;halt=true;}
    }
    static void RestoreLeft(int left,int length,int cost) {
        ++leftNodes;
        if(left+length>=saveFrom)Emit(-left,length,cost);
        if(halt || left+length>=target || cost>=budget)return;
        int index=budget-left,tip=sites[index];
        for(int a=0;a<dim;a++) {
            int v=tip^(1<<a);
            if(occupied[v] || contacts[v]!=1)continue;
            steps[index-1]=a;
            char[] w=new char[k];
            for(int j=0;j<k;j++)w[j]=(char)('0'+steps[index-1+j]);
            // The anchor is the first recorded window, so every restored window is missing.
            if(windows.Contains(Canon(new string(w))))continue;
            sites[index-1]=v;Mark(v,true);RestoreLeft(left+1,length,cost+1);Mark(v,false);
            if(halt)return;
        }
    }
    static void Extend(Move m,int axis,int n,int used,int cost) {
        int v=sites[budget+n]^(1<<axis);
        if(occupied[v] || contacts[v]!=1)return;
        int before=last[axis];last[axis]=n;
        steps[budget+n]=axis;sites[budget+n+1]=v;Mark(v,true);
        Walk(m.suffix,n+1,Math.Max(used,axis+1),cost);
        Mark(v,false);last[axis]=before;
    }
    static void Walk(State state,int n,int used,int cost) {
        if(limit>0 && nodes>=limit){halt=true;return;}
        ++nodes;++levels[n];++visitsByCost[cost];
        if(n+budget-cost>=saveFrom)RestoreLeft(0,n,cost);
        if(halt || n>=target)return;
        foreach(Move m in state.moves) {
            int nextCost=cost+(m.known?0:1);
            if(nextCost>budget)break;
            int forced=k-1-m.suffix.word.Length;
            // Before another recognised window, at least 'forced' new windows are missing.
            // An initial missing prefix can use the same remaining allowance.
            if(nextCost+Math.Min(forced,Math.Max(0,saveFrom-(n+1)))>budget)continue;
            if(m.lag>0) {
                Extend(m,steps[budget+n-m.lag],n,used,nextCost);
            } else {
                for(int a=0;a<dim && a<=used;a++) {
                    if(last[a]<n-state.word.Length)Extend(m,a,n,used,nextCost);
                    if(halt)return;
                }
            }
            if(halt)return;
        }
    }
    static void Start(string word) {
        Array.Clear(contacts,0,512);Array.Clear(occupied,0,512);
        for(int a=0;a<9;a++)last[a]=-1000;
        int v=0;sites[budget]=0;Mark(v,true);
        for(int j=0;j<k;j++) {
            int a=word[j]-'0';steps[budget+j]=a;last[a]=j;v^=1<<a;
            if(occupied[v] || contacts[v]!=1)throw new Exception("Induced seed required");
            Mark(v,true);sites[budget+j+1]=v;
        }
        Walk(states[Canon(word.Substring(1))],k,word.Distinct().Count(),0);
    }
    static void Main(string[] args) {
        k=int.Parse(args[1]);budget=int.Parse(args[2]);target=int.Parse(args[3]);
        saveFrom=int.Parse(args[4]);limit=long.Parse(args[5]);
        firstRoot=int.Parse(args[6]);lastRoot=int.Parse(args[7]);dim=int.Parse(args[9]);
        Build(File.ReadAllLines(args[0]));minCost=-1;
        using(output=new StreamWriter(args[8])) {
            foreach(string word in windows) {
                if(rootId>=lastRoot || halt)break;
                if(rootId>=firstRoot){Start(word);if(!halt)++rootsDone;}
                ++rootId;
            }
            output.WriteLine("TOTAL "+windows.Count+" "+states.Count+" "+rootsDone+" "+nodes+" "+leftNodes+" "+minCost);
            output.WriteLine("LEVELS "+string.Join(",",levels.Take(target+1)));
            output.WriteLine("COSTS "+string.Join(",",visitsByCost.Take(budget+1)));
        }
    }
}
