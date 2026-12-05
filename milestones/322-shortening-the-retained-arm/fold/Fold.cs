using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

// One variable for each run between successive split-direction steps.
public class Fold {
    public static int[] Lift(int[] walk, int axis) {
        int split = 1 << axis, count = walk.Length;
        int[] run = new int[count];
        int[] first = Enumerable.Repeat(-1,256).ToArray();
        int[] next = new int[count];
        for (int j=0; j<count; j++) {
            if (j>0) run[j]=run[j-1]+((walk[j]^walk[j-1])==split ? 1 : 0);
            next[j]=first[walk[j]];
            first[walk[j]]=j;
        }
        int n=run[count-1]+1;
        int[] parent=Enumerable.Range(0,n).ToArray(), parity=new int[n];
        for (int j=0; j<count; j++) {
            for (int bit=-1;bit<8;bit++) {
                int mask=bit<0 ? 0 : 1<<bit;
                for(int i=first[walk[j]^mask];i>=0;i=next[i]) {
                    if(i>=j-1) continue;
                    if(mask==split) return null;
                    int a=run[i], b=run[j], p=1;
                    while(parent[a]!=a) {p^=parity[a];a=parent[a];}
                    while(parent[b]!=b) {p^=parity[b];b=parent[b];}
                    if(a==b) {if(p!=0)return null;}
                    else {parent[b]=a;parity[b]=p;}
                }
            }
        }
        int[] result=new int[count];
        for(int j=0;j<count;j++) {
            int a=run[j],p=0;
            while(parent[a]!=a) {p^=parity[a];a=parent[a];}
            result[j]=walk[j]^(p*(split|256));
        }
        return result;
    }
}

public class Joins {
    class Candidate {
        public int[] Arm;
        public int Gap;
        public int A;
    }
    class Connector {
        public int Axis;
        public int[] Sites;
        public int Offset {get {return Sites[Sites.Length-1];}}
    }
    static List<Connector>[] choices=new List<Connector>[256];
    static void Connectors(int axis,int[] sites,int r) {
        if(r==sites.Length) {
            int g=sites[r-1]^(1<<axis);
            if(choices[g]==null)choices[g]=new List<Connector>();
            choices[g].Add(new Connector{Axis=axis,Sites=(int[])sites.Clone()});return;
        }
        for(int b=0;b<8;b++){sites[r]=sites[r-1]^(1<<b);Connectors(axis,sites,r+1);}
    }
    static List<int[]> Read(string file) {
        return File.ReadLines(file).Select(s=>s.Split(',').Select(int.Parse).ToArray()).ToList();
    }
    static bool Next(int[] p) {
        int i=p.Length-2;
        while(i>=0 && p[i]>=p[i+1]) i--;
        if(i<0)return false;
        int j=p.Length-1;
        while(p[j]<=p[i])j--;
        int t=p[i];p[i]=p[j];p[j]=t;
        Array.Reverse(p,i+1,p.Length-i-1);
        return true;
    }
    public static void Main(string[] args) {
        var left=Read(args[0]);var right=Read(args[1]);
        int steps=int.Parse(args[2]);
        bool bridge=steps>0;
        for(int a=0;a<8;a++)Connectors(a,new int[steps+1],1);
        var candidates=new List<Candidate>();
        for(int i=0;i<left.Count;i++) {
            int[] arm=left[i];
            for(int g=0;g<256;g++) {
                if(choices[g]==null || (steps>1 && g==0))continue;
                if(bridge && g!=0 && Array.IndexOf(arm,g)>0)continue;
                candidates.Add(new Candidate{Arm=arm,Gap=g,A=i});
            }
        }
        int blocks=(candidates.Count+63)/64;
        var allowed=new ulong[blocks*256];
        for(int k=0;k<candidates.Count;k++) {
            var c=candidates[k];var prohibit=new bool[256];
            for(int j=bridge?0:1;j<c.Arm.Length;j++)prohibit[c.Arm[j]^c.Gap]=true;
            for(int v=1;v<256;v++)if(!prohibit[v])allowed[(k>>6)*256+v]|=1UL<<(k%64);
        }
        int[] perm=Enumerable.Range(0,8).ToArray(), map=new int[256], low=new int[256];
        for(int i=0;i<8;i++)low[1<<i]=i;
        var orders=right.Select(arm=>Enumerable.Range(1,arm.Length-1)
            .OrderBy(i=>(i*67)%arm.Length).Select(i=>arm[i]).ToArray()).ToArray();
        var mapped=orders.Select(order=>new int[order.Length]).ToArray();
        long passed=0, lifts=0;
        int permutationCount=0;
        using(var output=new StreamWriter(args[3])) {
            do {
                permutationCount++;
                for(int v=1;v<256;v++)map[v]=map[v&(v-1)]|(1<<perm[low[v&-v]]);
                for(int b=0;b<right.Count;b++) {
                    int[] order=orders[b];
                    // Cache the first probes across blocks.
                    int[] probes=mapped[b];
                    for(int i=0;i<order.Length;i++)probes[i]=map[order[i]];
                    for(int block=0;block<blocks;block++) {
                        int pos=block*256;
                        ulong bits=allowed[pos+probes[0]];
                        for(int i=1;bits!=0 && i<probes.Length;i++)bits&=allowed[pos+probes[i]];
                        for(int bit=0;bits!=0;bit++,bits>>=1)if((bits&1)!=0) {
                            var c=candidates[64*block+bit];
                            foreach(var join in choices[c.Gap]) {
                                int a=join.Axis,offset=join.Offset;
                                passed++;
                                var w=c.Arm.Reverse().Concat(join.Sites.Skip(1).Take(Math.Max(0,steps-1)))
                                    .Concat(right[b].Skip(bridge?0:1).Select(v=>map[v]^offset)).ToArray();
                                var p=Fold.Lift(w,a);
                                if(p==null)continue;
                                lifts++;
                                if(lifts<=4)output.WriteLine(c.A+" "+b+" "+string.Join(",",perm)+" "+a+" "+string.Join(",",join.Sites)+" "+string.Join(",",p));
                            }
                        }
                    }
                }
            } while(Next(perm));
        }
        Console.WriteLine(permutationCount+" "+passed+" "+lifts);
    }
}
