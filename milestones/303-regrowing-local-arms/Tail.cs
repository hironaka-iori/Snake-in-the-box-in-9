using System;
using System.IO;
using System.Collections.Generic;

// At a fixed core, grow the left tail first. At each possible left length
// grow the entire right tail, retaining all forbidden neighbours of the left.
class Tail {
    static StreamWriter output;
    static readonly bool[] occupied=new bool[512];
    static readonly int[] contacts=new int[512], path=new int[385], core=new int[193];
    static readonly long[] levels=new long[193];
    static readonly long[,] placements=new long[193,193];
    static readonly HashSet<string> seen=new HashSet<string>();
    static int n, maxLeft;
    static long limit, visited, directed, expanded;
    static bool balanced;
    public static bool Finished;

    public static void Initialise(string[] args) {
        output=new StreamWriter(args[4]);maxLeft=int.Parse(args[5]);limit=long.Parse(args[6]);
        balanced=args[7]=="balanced";
    }
    static void Mark(int v,int d) {
        occupied[v]=d==1;
        for(int j=0;j<9;j++)contacts[v^(1<<j)]+=d;
    }
    static string Word(int start,int end,int step) {
        int[] labels=new int[512];int rank=0;
        char[] w=new char[Math.Abs(end-start)];
        for(int i=0;start!=end;i++,start+=step) {
            int x=path[start]^path[start+step];
            if(labels[x]==0)labels[x]=++rank;
            w[i]=(char)('0'+labels[x]-1);
        }
        return new string(w);
    }
    static void Record(int lo,int hi) {
        int edges=hi-lo,left=192-lo;
        ++levels[edges];++placements[edges,left];
        if(edges<191)return;
        string f=Word(lo,hi,1),r=Word(hi,lo,-1);
        if(seen.Add(String.CompareOrdinal(f,r)<=0?f:r)) {
            output.WriteLine("PATH "+edges+" "+left+" "+f);output.Flush();
        }
        if(edges==192)Finished=true;
    }
    static void Right(int lo,int hi) {
        if(Finished)return;
        if(limit>0 && visited>=limit){Finished=true;return;}
        ++visited;Record(lo,hi);
        if(Finished)return;
        int tip=path[hi];
        for(int j=0;j<9;j++){
            int w=tip^(1<<j);
            if(occupied[w] || contacts[w]!=1)continue;
            path[hi+1]=w;Mark(w,1);Right(lo,hi+1);Mark(w,-1);
            if(Finished)return;
        }
    }
    static void Left(int lo,int hi) {
        Right(lo,hi);
        if(Finished || 192-lo>=maxLeft || hi-lo>=192)return;
        for(int j=0;j<9;j++) {
            int w=path[lo]^(1<<j);
            if(occupied[w] || contacts[w]!=1)continue;
            path[lo-1]=w;Mark(w,1);Left(lo-1,hi);Mark(w,-1);
            if(Finished)return;
        }
    }
    static bool Visit() {
        if(limit>0 && visited>=limit)Finished=true;
        if(Finished)return false;
        ++visited;return true;
    }
    static bool CanReach(int tip,int remaining) {
        if(remaining==0)return true;
        if(!Visit())return false;
        for(int a=0;a<9;a++){
            int v=tip^(1<<a);
            if(occupied[v] || contacts[v]!=1)continue;
            Mark(v,1);bool found=CanReach(v,remaining-1);Mark(v,-1);
            if(found)return true;
        }
        return false;
    }
    static int Choices(int tip) {
        int total=0;
        for(int a=0;a<9;a++){
            int v=tip^(1<<a);
            if(!occupied[v] && contacts[v]==1)++total;
        }
        return total;
    }
    static void ExactEnds(int lo,int hi,int left,int right) {
        if(!Visit())return;
        if(left+right==0){Record(lo,hi);return;}
        // The order of extending the ends is immaterial. Choose the more
        // constrained end dynamically; every compatible pair remains reachable.
        bool takeLeft=right==0 || (left!=0 && Choices(path[lo])<=Choices(path[hi]));
        int tip=takeLeft?path[lo]:path[hi];
        for(int a=0;a<9;a++){
            int v=tip^(1<<a);
            if(occupied[v] || contacts[v]!=1)continue;
            if(takeLeft)path[lo-1]=v;else path[hi+1]=v;
            Mark(v,1);
            ExactEnds(takeLeft?lo-1:lo,takeLeft?hi:hi+1,takeLeft?left-1:left,takeLeft?right:right-1);
            Mark(v,-1);
            if(Finished)return;
        }
    }
    static void Middle() {
        int lo=192,hi=192+n,min=(191-n)/2;
        bool leftFirst=Choices(path[lo])<=Choices(path[hi]);
        if(!CanReach(path[leftFirst?lo:hi],min) || !CanReach(path[leftFirst?hi:lo],min))return;
        for(int target=191;target<=192 && !Finished;target++){
            int x=(target-n)/2,y=target-n-x;
            ExactEnds(lo,hi,x,y);
            if(x!=y && !Finished)ExactEnds(lo,hi,y,x);
        }
    }
    public static void Core(int[] steps,int length) {
        ++directed;n=length;int v=0;
        core[0]=path[192]=0;
        for(int i=0;i<n;i++){v^=1<<steps[i];core[i+1]=path[193+i]=v;}
        // For asymmetric left bounds both orientations are necessary.
        if(maxLeft>=192-n && String.CompareOrdinal(Word(192,192+n,1),Word(192+n,192,-1))>0)return;
        ++expanded;
        for(int i=0;i<=n;i++)Mark(core[i],1);
        if(balanced)Middle();else Left(192,192+n);
        for(int i=0;i<=n;i++)Mark(core[i],-1);
    }
    public static void Close() {
        for(int e=n;e<=192;e++)if(levels[e]>0)output.WriteLine("LEVEL "+e+" "+levels[e]);
        for(int l=0;l<=192-n;l++)
            output.WriteLine("SPLIT "+l+" "+placements[190,l]+" "+placements[191,l]+" "+placements[192,l]);
        output.WriteLine("TOTAL "+directed+" "+expanded+" "+visited+" "+(Finished?"partial":"complete"));
        output.Close();
    }
}
