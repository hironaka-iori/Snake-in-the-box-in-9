using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

partial class Replay {
    static int limit, record, leftLength, rightLength, coreLo, coreHi;
    static int[] sites=new int[514], contacts=new int[512];
    static bool[] occupied=new bool[512];
    static HashSet<string> doneCores=new HashSet<string>(), high=new HashSet<string>(), archive;
    static int[] matched=new int[513], fresh=new int[513];
    static long freeVisits, expanded;
    static int resets;
    static bool winner;
    static string outputFolder;

    static HashSet<string> Segments(int[][] paths,int length,bool terminal) {
        var result=new HashSet<string>();
        foreach(int[] q in paths) {
            for(int i=0;i+length<q.Length;i++) {
                if(terminal && i!=0 && i+length+1!=q.Length)continue;
                result.Add(Normal(q,i,i+length));result.Add(Normal(q,i+length,i));
            }
        }
        return result;
    }

    static void Occupy(int v,bool on) {
        occupied[v]=on;
        for(int j=0;j<n;j++)contacts[v^(1<<j)]+=on?1:-1;
    }
    static void Report(int lo,int hi) {
        if(hi-lo<record)return;
        string f=Normal(sites,lo,hi),r=Normal(sites,hi,lo);
        string key=String.CompareOrdinal(f,r)<=0?f:r;
        if(!high.Add(key))return;
        int len=hi-lo;
        bool known=archive.Contains(key);
        if(known)matched[len]++;else fresh[len]++;
        bool retain=!known || matched[len]==1;
        if(retain) {
            var q=new int[len+1];Array.Copy(sites,lo,q,0,len+1);
            words.WriteLine((coreLo-lo)+" "+leftLength+" "+rightLength+" "+(hi-coreHi)+" "+key+" "+string.Join(",",q));
            words.Flush();
        }
        if(n==9 && len==limit)winner=true;
    }
    static void ExtendRight(int lo,int hi) {
        ++freeVisits;Report(lo,hi);
        if(hi-lo==limit || winner)return;
        int tip=sites[hi];
        for(int a=0;a<n;a++) {
            int w=tip^(1<<a);
            if(occupied[w] || contacts[w]!=1)continue;
            Occupy(w,true);sites[hi+1]=w;ExtendRight(lo,hi+1);Occupy(w,false);
            if(winner)return;
        }
    }
    static void ExtendLeft(int lo,int hi) {
        ExtendRight(lo,hi);
        if(hi-lo==limit || winner)return;
        int tip=sites[lo];
        for(int a=0;a<n;a++) {
            int w=tip^(1<<a);
            if(occupied[w] || contacts[w]!=1)continue;
            Occupy(w,true);sites[lo-1]=w;ExtendLeft(lo-1,hi);Occupy(w,false);
            if(winner)return;
        }
    }
    static void ExtendCore(int[] q,string key) {
        if(winner || !doneCores.Add(key))return;
        ++expanded;
        // Forget old work when the cache fills. A repeated examination has
        // no effect on membership or on the distinct high-path counts.
        if(doneCores.Count>=48000){doneCores.Clear();++resets;}
        if(leftLength<rightLength)Array.Reverse(q);
        coreLo=limit-target;coreHi=coreLo+target;
        Array.Copy(q,0,sites,coreLo,q.Length);
        foreach(int v in q)Occupy(v,true);
        ExtendLeft(coreLo,coreHi);
        foreach(int v in q)Occupy(v,false);
    }
    public static void Construct(string[] args) {
        n=int.Parse(args[2]);size=1<<n;target=int.Parse(args[3]);limit=int.Parse(args[4]);record=int.Parse(args[5]);
        outputFolder=args[7];bool both=args[8]=="all";
        var paths=File.ReadAllLines(args[0]).Select(s=>Array.ConvertAll(s.Split(','),int.Parse)).ToArray();
        archive=new HashSet<string>(File.ReadAllLines(args[1]));
        for(int u=1;u<size;u++)weight[u]=weight[u>>1]+(u&1);
        foreach(int x in Array.ConvertAll(args[6].Split(','),int.Parse)) {
            leftLength=x;rightLength=target-x;
            string dest=Path.Combine(outputFolder,x.ToString("D3"));
            if(File.Exists(dest+".txt"))continue;
            var left=Segments(paths,leftLength,!both).OrderBy(w=>w,StringComparer.Ordinal).Select(w=>new Arm(w)).ToArray();
            var right=Segments(paths,rightLength,false).OrderBy(w=>w,StringComparer.Ordinal).ToArray();
            pairs=placements=shellPass=candidates=nodes=freeVisits=expanded=0;resets=0;
            Array.Clear(matched,0,513);Array.Clear(fresh,0,513);high.Clear();doneCores.Clear();
            using(words=new StreamWriter(dest+".paths")) {
                foreach(string s in right){
                    Arm b=new Arm(s);
                    foreach(Arm a in left){
                        if(leftLength<rightLength)Join(b,a);else Join(a,b);
                        if(winner)break;
                    }
                    if(winner)break;
                }
            }
            File.WriteAllLines(dest+".tmp",new[]{
                String.Join(" ",new long[]{leftLength,rightLength,left.Length,right.Length,pairs,shellPass,candidates,nodes,placements,expanded,resets,freeVisits}),
                string.Join(" ",matched.Skip(record).Take(limit-record+1)),
                string.Join(" ",fresh.Skip(record).Take(limit-record+1))});
            File.Move(dest+".tmp",dest+".txt");
            Console.WriteLine("left "+x+" pair count "+pairs+" base placements "+placements+" distinct high "+high.Count);
            if(winner)return;
        }
    }
}
class RegrowMain { static void Main(string[] args) { Replay.Construct(args); } }
