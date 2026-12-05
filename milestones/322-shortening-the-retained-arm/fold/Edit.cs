using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

// Replace a projected segment, freely relift both arms and the new segment.
class Edit {
    static int[] path, projected, middle;
    static int[] first=new int[256], last=new int[256];
    static int[,] blocked;
    static int removed, added, axis, other, donor, dimension;
    static List<int[]>[] words=new List<int[]>[256];
    static List<int> offsets=new List<int>();
    static int wordsPerCut;
    static long attempts, across, inside, successes;
    static StreamWriter output;
    static HashSet<string> examples=new HashSet<string>();
    static HashSet<int> placements=new HashSet<int>();
    static int Project(int v) {
        int low=v&((1<<other)-1), high=(v>>(other+1))<<other;
        return (low|high)^(((v>>other)&1)<<axis);
    }
    static void SetFolds() {
        projected=path.Select(Project).ToArray();
        int n=path.Length;
        for(int v=0;v<256;v++){first[v]=n;last[v]=-1;}
        for(int i=0;i<n;i++){first[projected[i]]=Math.Min(i,first[projected[i]]);last[projected[i]]=i;}
        blocked=new int[256,n+1];
        // An old prefix index x and an old suffix index y exclude all cuts
        // x <= i <= y-removed whenever their new sites form a split-axis chord.
        for(int x=0;x<n;x++)for(int y=x+removed;y<n;y++){
            if(x==y && added==1)continue;
            int delta=projected[x]^projected[y];
            blocked[delta,x]++;blocked[delta,y-removed+1]--;
        }
        for(int v=0;v<256;v++)for(int i=1;i<n;i++)blocked[v,i]+=blocked[v,i-1];
    }
    static string Shape(int[] p) {
        char[] forward=new char[p.Length-1],back=new char[p.Length-1];
        int[] ma=new int[512],mb=new int[512];
        int a=0,b=0;
        for(int i=0;i<forward.Length;i++){
            int v=p[i]^p[i+1],w=p[p.Length-1-i]^p[p.Length-2-i];
            if(ma[v]==0)ma[v]=++a;if(mb[w]==0)mb[w]=++b;
            forward[i]=(char)('a'+ma[v]-1);back[i]=(char)('a'+mb[w]-1);
        }
        string f=new string(forward),r=new string(back);
        return String.CompareOrdinal(f,r)<0?f:r;
    }
    static void TryWord(int i,int j,int shift) {
        int folded=1<<axis;
        for(int r=2;r<=added;r++)
            if(middle[r]==middle[r-2] && (middle[r]^middle[r-1])!=folded)return;
        if(i>0 && (projected[i-1]^projected[i])==middle[1] && middle[1]!=folded)return;
        if(j+1<path.Length){
            int lastStep=middle[added]^middle[added-1];
            if((projected[j+1]^projected[j])==lastStep && lastStep!=folded)return;
        }
        for(int r=1;r<added;r++){
            int v=projected[i]^middle[r]^folded;
            if(first[v]<=i-(r==1?1:0) || last[v^shift]>=j+(r==added-1?1:0))return;
            for(int s=0;s<r-1;s++)if((middle[s]^middle[r])==folded)return;
        }
        inside++;
        int[] w=new int[path.Length+added-removed];
        Array.Copy(projected,w,i+1);
        for(int r=1;r<added;r++)w[i+r]=projected[i]^middle[r];
        for(int t=j;t<path.Length;t++)w[i+added+t-j]=projected[t]^shift;
        var p=Fold.Lift(w,axis);
        if(p==null)return;
        successes++;
        placements.Add(((axis*9+other)*512+i)*256+shift);
        string key=Shape(p);
        if(examples.Count<100 && examples.Add(key))
            output.WriteLine("W "+donor+" "+axis+" "+other+" "+i+" "+string.Join(",",middle)+" "+string.Join(",",p));
    }
    static void BuildWords(int r) {
        if(r>added){
            int delta=middle[added];
            if(words[delta]==null){words[delta]=new List<int[]>();offsets.Add(delta);}
            words[delta].Add((int[])middle.Clone());wordsPerCut++;return;
        }
        for(int k=0;k<dimension-1;k++){
            middle[r]=middle[r-1]^(1<<k);
            BuildWords(r+1);
        }
    }
    public static void Main(string[] args) {
        removed=int.Parse(args[2]);added=int.Parse(args[3]);dimension=int.Parse(args[4]);
        middle=new int[added+1];
        BuildWords(1);
        using(output=new StreamWriter(args[1])) {
            foreach(string line in File.ReadLines(args[0])) {
                string[] row=line.Split(' ');donor=int.Parse(row[0]);
                path=row[1].Split(',').Select(int.Parse).ToArray();
                placements.Clear();
                long before=successes;
                for(axis=0;axis<dimension;axis++)for(other=axis+1;other<dimension;other++){
                    SetFolds();
                    for(int i=0;i+removed<path.Length;i++){
                        int j=i+removed;
                        attempts+=wordsPerCut;
                        foreach(int delta in offsets){
                            int shift=projected[i]^projected[j]^delta;
                            if(blocked[shift^(1<<axis),i]!=0)continue;
                            across+=words[delta].Count;
                            foreach(int[] bridge in words[delta]){middle=bridge;TryWord(i,j,shift);}
                        }
                    }
                }
                output.WriteLine("D "+donor+" "+(successes-before));
                if(placements.Count>0)output.WriteLine("P "+donor+" "+string.Join(",",placements.OrderBy(v=>v)));
            }
        }
        Console.WriteLine(attempts+" "+across+" "+inside+" "+successes+" "+examples.Count);
    }
}
