using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

// The projection is stored with the distinguished bit cleared. An inserted
// crossing visits both copies of a site and reverses the face for the suffix.
class Lift {
    readonly int[] q;
    readonly int bit;
    readonly List<int>[] chords;
    int best;
    int[] witness;
    int lo, hi;
    long windows, candidates, leaves;
    int maxComponents;

    Lift(int[] donor, int axis, int dimension) {
        bit=1<<axis;
        var projection=new List<int>();
        foreach(int v in donor) {
            int x=v & ~bit;
            if(projection.Count==0 || projection[projection.Count-1]!=x) projection.Add(x);
        }
        q=projection.ToArray();
        var positions=new Dictionary<int,int>();
        chords=new List<int>[q.Length];
        for(int j=0;j<q.Length;j++) {
            chords[j]=new List<int>();
            for(int b=0;b<dimension;b++) {
                int i;
                if(b!=axis && positions.TryGetValue(q[j]^(1<<b),out i) && i<j-1) chords[j].Add(i);
            }
            positions.Add(q[j],j);
        }
        best=donor.Length-1;
        witness=donor;
        lo=0; hi=q.Length-1;
    }

    // Union with a prescribed exclusive-or of the colours at the two positions.
    class Parity {
        readonly int[] parent, delta;
        public Parity(int n) {parent=Enumerable.Range(0,n).ToArray(); delta=new int[n];}
        public int Root(int i) {
            if(parent[i]!=i) {
                int old=parent[i];
                parent[i]=Root(old);
                delta[i]^=delta[old];
            }
            return parent[i];
        }
        public int Sign(int i) {Root(i);return delta[i];}
        public bool Join(int i,int j,int d) {
            int a=Root(i),b=Root(j),s=delta[i]^delta[j]^d;
            if(a==b)return s==0;
            parent[b]=a;delta[b]=s;return true;
        }
    }

    void Record(int l,int r,bool[] cross) {
        var seq=new List<int>();
        int side=0;
        for(int i=l;i<=r;i++) {
            seq.Add(q[i]^side);
            if(cross[i]) {side^=bit;seq.Add(q[i]^side);}
        }
        if(seq.Count-1>best) {best=seq.Count-1;witness=seq.ToArray();lo=l;hi=r;}
    }

    void Exact(int l,int r,int[] degree) {
        var marks=new List<int>();
        int cap=0,run=0;
        for(int i=l;i<=r;i++) {
            if(degree[i]==0)run++;
            else {cap+=(run+1)/2;run=0;marks.Add(i);}
        }
        cap+=(run+1)/2;
        int upper=r-l+cap;
        if(upper<=best)return;
        candidates++;
        var cross=new bool[q.Length];
        if(marks.Count==0) {
            for(int k=l;k<=r;k+=2)cross[k]=true;
            Record(l,r,cross);return;
        }
        var uf=new Parity(q.Length);
        foreach(int j in marks)foreach(int i in chords[j]) if(i>=l && !uf.Join(i,j,1))return;
        for(int i=1;i<marks.Count;i++)
            if(marks[i]==marks[i-1]+1 && !uf.Join(marks[i-1],marks[i],0))return;

        var ids=new Dictionary<int,int>();
        var comp=new int[marks.Count];var sign=new int[marks.Count];
        for(int i=0;i<marks.Count;i++) {
            int root=uf.Root(marks[i]);
            if(!ids.ContainsKey(root))ids.Add(root,ids.Count);
            comp[i]=ids[root];sign[i]=uf.Sign(marks[i]);
        }
        maxComponents=Math.Max(maxComponents,ids.Count);
        var values=Enumerable.Repeat(-1,ids.Count).ToArray();
        values[0]=0;
        Action<int> visit=null;
        visit=delegate(int k) {
            int lost=0;
            for(int i=1;i<marks.Count;i++) {
                int a=values[comp[i-1]],b=values[comp[i]];
                if(a<0 || b<0)continue;
                int parity=a^b^sign[i-1]^sign[i],gapCap=(marks[i]-marks[i-1])/2;
                if((gapCap&1)!=parity)lost++;
            }
            if(upper-lost<=best)return;
            if(k<values.Length) {
                for(int c=0;c<2;c++){values[k]=c;visit(k+1);}
                values[k]=-1;return;
            }
            leaves++;
            Array.Clear(cross,0,cross.Length);
            for(int j=l;j<marks[0];j+=2)cross[j]=true;
            for(int i=1;i<marks.Count;i++) {
                int c=(marks[i]-marks[i-1])/2;
                int parity=values[comp[i-1]]^values[comp[i]]^sign[i-1]^sign[i];
                if((c&1)!=parity)c--;
                if(c<0)throw new Exception("Empty gap with incompatible colours");
                for(int h=0;h<c;h++)cross[marks[i-1]+1+2*h]=true;
            }
            for(int j=marks[marks.Count-1]+1;j<=r;j+=2)cross[j]=true;
            Record(l,r,cross);
            if(best!=upper-lost)throw new Exception("Reconstruction does not attain the assigned bound");
        };
        visit(1);
    }

    void Search() {
        for(int l=0;l<q.Length;l++) {
            int[] degree=new int[q.Length];
            int free=0;
            for(int r=l;r<q.Length;r++) {
                windows++;
                free++;
                foreach(int i in chords[r]) if(i>=l) {
                    if(degree[i]++==0)free--;
                    if(degree[r]++==0)free--;
                }
                if(r-l+free>best)Exact(l,r,degree);
            }
        }
    }

    static void Main(string[] args) {
        using(var output=new StreamWriter(args[1]))
            foreach(string line in File.ReadLines(args[0])) {
                string[] f=line.Split('\t');int d=int.Parse(f[1]);int[] donor=Array.ConvertAll(f[2].Split(','),int.Parse);
                for(int axis=0;axis<d;axis++) {
                    var solve=new Lift(donor,axis,d);solve.Search();
                    output.WriteLine(string.Join("\t",new object[]{f[0],axis,solve.q.Length,solve.windows,solve.candidates,solve.maxComponents,solve.leaves,solve.best,solve.lo,solve.hi,solve.best==donor.Length-1?"":string.Join(",",solve.witness)}));
                }
            }
    }
}
