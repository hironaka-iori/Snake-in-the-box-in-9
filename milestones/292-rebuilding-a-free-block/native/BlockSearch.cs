using System;
using System.IO;
using System.Collections.Generic;

class BlockSearch {
    readonly int dim, size, wanted;
    readonly long cap;
    readonly List<int[]> runs;
    readonly int[,] near;
    readonly int[] contacts, colour, keptColour, queue, seen;
    readonly bool[] kept;
    int stamp, count, goal, firstEnd, secondEnd;
    long nodes, bridges, bounds;
    bool limited;
    int[] witness;

    BlockSearch(int dimension, int target, long budget, List<int[]> blocks) {
        dim = dimension; size = 1 << dim; wanted = target + 1; cap = budget; runs = blocks;
        near = new int[size,dim]; contacts = new int[size]; colour = new int[size];
        keptColour = new int[2]; queue = new int[size]; seen = new int[size]; kept = new bool[size];
        for (int v=0; v<size; v++) {
            if (v!=0) colour[v] = 1-colour[v & (v-1)];
            for (int j=0; j<dim; j++) near[v,j] = v ^ (1<<j);
        }
        foreach (var block in runs) foreach (int v in block) Mark(v,1);
    }
    void Mark(int v,int delta) {
        kept[v] = delta>0; count += delta; keptColour[colour[v]] += delta;
        for (int j=0; j<dim; j++) contacts[near[v,j]] += delta;
    }
    static bool Adj(int u,int v) {
        if (v<0 || u==v) return false;
        int x=u^v; return (x & (x-1))==0;
    }
    bool Visit() {
        if (nodes>=cap) { limited=true; return false; }
        nodes++; return true;
    }
    bool Fits(int v,int a,int b,int c,int d) {
        if (kept[v]) return false;
        int n=contacts[v];
        if (n==0) return true;
        if (n>2) return false;
        int allowed=Adj(v,a)?1:0;
        if (b!=a && Adj(v,b)) allowed++;
        if (c!=a && c!=b && Adj(v,c)) allowed++;
        if (d!=a && d!=b && d!=c && Adj(v,d)) allowed++;
        return allowed==n;
    }
    void SeedQueue(int tip,int a,int b,int c,int d,ref int n) {
        if (tip<0) return;
        for (int j=0; j<dim; j++) {
            int v=near[tip,j];
            if (seen[v]==stamp || !Fits(v,a,b,c,d)) continue;
            seen[v]=stamp; queue[n++]=v;
        }
    }
    // Optional future vertices must be reachable from a still usable end,
    // and may touch the existing forest only at such ends.
    bool Enough(int a,int b,int c,int d) {
        if (count>=wanted) return true;
        bounds++;
        if (++stamp==int.MaxValue) { Array.Clear(seen,0,size); stamp=1; }
        int n=0,even=keptColour[0],odd=keptColour[1];
        SeedQueue(a,a,b,c,d,ref n);
        if (b!=a) SeedQueue(b,a,b,c,d,ref n);
        if (c!=a && c!=b) SeedQueue(c,a,b,c,d,ref n);
        if (d!=a && d!=b && d!=c) SeedQueue(d,a,b,c,d,ref n);
        for (int k=0; k<n; k++) {
            int v=queue[k];
            if (colour[v]==0) even++; else odd++;
            if (even+odd>=wanted && 2*Math.Min(even,odd)+1>=wanted) return true;
            for (int j=0;j<dim;j++) {
                int w=near[v,j];
                if (seen[w]==stamp || !Fits(w,a,b,c,d)) continue;
                seen[w]=stamp; queue[n++]=w;
            }
        }
        return false;
    }
    void Recover() {
        int end=-1;
        for (int v=0; v<size; v++) if (kept[v] && contacts[v]<=1) { end=v; break; }
        if (end<0) throw new Exception("Induced vertex set has no endpoint");
        witness=new int[count]; int prev=-1,cur=end;
        for (int i=0;i<count;i++) {
            if (cur<0) throw new Exception("Disconnected vertex set");
            witness[i]=cur; int next=-1;
            for (int j=0;j<dim;j++) {
                int w=near[cur,j]; if (!kept[w] || w==prev) continue;
                if (next>=0) throw new Exception("Branched vertex set");
                next=w;
            }
            prev=cur; cur=next;
        }
        if (cur>=0) throw new Exception("Invalid path length");
    }
    int Choices(int tip) {
        int n=0;
        for (int j=0;j<dim;j++) {
            int w=near[tip,j]; if (!kept[w] && contacts[w]==1) n++;
        }
        return n;
    }
    bool Grow(int tip,int other) {
        if (!Visit()) return false;
        if (count>=wanted) { Recover(); return true; }
        if (!Enough(tip,other,-1,-1)) return false;
        if (other>=0 && Grow(other,-1)) return true;
        if (limited) return false;
        for (int j=0;j<dim;j++) {
            int w=near[tip,j];
            if (kept[w] || contacts[w]!=1) continue;
            Mark(w,1); bool found=Grow(w,other); Mark(w,-1);
            if (found || limited) return found;
        }
        return false;
    }
    bool Tails(int a,int b) {
        return Choices(a)<=Choices(b) ? Grow(a,b) : Grow(b,a);
    }
    bool Connect(int tip) {
        if (!Visit() || !Enough(tip,goal,firstEnd,secondEnd)) return false;
        for (int j=0;j<dim;j++) {
            int w=near[tip,j]; if (kept[w]) continue;
            bool closes=Adj(w,goal);
            if (contacts[w]!=(closes?2:1)) continue;
            Mark(w,1);
            bool found;
            if (closes) { bridges++; found=Tails(firstEnd,secondEnd); }
            else found=Connect(w);
            Mark(w,-1);
            if (found || limited) return found;
        }
        return false;
    }
    bool Run() {
        if (wanted>size) return false;
        if (runs.Count==0) {
            // Translate one endpoint to zero. No prescribed vertex breaks translation symmetry.
            Mark(0,1); return Grow(0,-1);
        }
        int[] a=runs[0];
        if (runs.Count==1) return Tails(a[0],a[a.Length-1]);
        int[] b=runs[1];
        foreach (int i in a.Length==1 ? new[]{0} : new[]{0,a.Length-1}) {
            foreach (int j in b.Length==1 ? new[]{0} : new[]{0,b.Length-1}) {
                firstEnd=a[a.Length-1-i]; secondEnd=b[b.Length-1-j]; goal=b[j];
                if (Connect(a[i])) return true;
                if (limited) return false;
            }
        }
        return false;
    }
    public static void Main(string[] args) {
        foreach (string line in File.ReadLines(args[0])) {
            string[] fields=line.Split('\t');
            var blocks=new List<int[]>();
            if (fields[4]!="-") foreach (string word in fields[4].Split(';'))
                blocks.Add(Array.ConvertAll(word.Split(','),int.Parse));
            var s=new BlockSearch(int.Parse(fields[1]),int.Parse(fields[2]),long.Parse(fields[3]),blocks);
            bool found=s.Run();
            Console.WriteLine(String.Join("\t", fields[0],found?"witness":s.limited?"open":"excluded",
                s.nodes.ToString(),s.bridges.ToString(),s.bounds.ToString(),found?String.Join(",",s.witness):"-"));
        }
    }
}
