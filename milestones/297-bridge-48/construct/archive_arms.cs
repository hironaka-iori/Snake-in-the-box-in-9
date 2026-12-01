using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

class ArchiveArms
{
    struct Occ { public int word,start; }
    class Arm
    {
        public int[] path;
        public ulong inner;
        public double priority;
        public int word,start,k,join;
    }
    static List<int[]> words=new List<int[]>();
    static int[] lengths={14,10,7,5};
    static Dictionary<long,List<Occ>>[] catalogues;
    static int[] core,full=new int[512],trace=new int[512],axis=new int[512],count=new int[512];
    static bool[] blocked=new bool[512];
    static Dictionary<ulong,Arm> bank;
    static HashSet<ulong> queried;
    static int armSide,queries,occLimit,mapLimit,pool,minArm,lower,matched;
    static bool rankedMode;
    static Dictionary<int,HashSet<ulong>>[] cuts={new Dictionary<int,HashSet<ulong>>(),new Dictionary<int,HashSet<ulong>>()};
    static List<int[]> contacts;
    static long aligned,terminals;
    static List<int[]>[] starters=new List<int[]>[]{new List<int[]>(),new List<int[]>()};
    static Random rng;
    static readonly int[] delta=Enumerable.Range(0,9).Select(i=>1<<i).ToArray();

    static ulong Hash(int[] seq,int a,int n) {
        ulong h=14695981039346656037UL;
        for(int i=a;i<a+n;i++)h=(h^(uint)seq[i])*1099511628211UL;
        return h;
    }
    static long Key(int[] seq,int i,int k) {
        long key=0, assigned=0;
        int next=1;
        for(int j=0;j<k;j++){
            int pos=seq[i+j]*4;
            int label=(int)((assigned>>pos)&15);
            if(label==0){label=next++;assigned|=(long)label<<pos;}
            key=key*10+label;
        }
        return key;
    }
    static void Catalogue(string file) {
        foreach(string w in File.ReadLines(file)){
            int[] axes=Array.ConvertAll(w.ToCharArray(),ch=>ch-'0');
            words.Add(axes);words.Add(axes.Reverse().ToArray());
        }
        catalogues=new Dictionary<long,List<Occ>>[lengths.Length];
        for(int h=0;h<lengths.Length;h++){
            int k=lengths[h];var index=new Dictionary<long,List<Occ>>();
            for(int w=0;w<words.Count;w++)for(int i=0;i+k+4<=words[w].Length;i++){
                long key=Key(words[w],i,k);List<Occ> positions;
                if(!index.TryGetValue(key,out positions))index.Add(key,positions=new List<Occ>());
                positions.Add(new Occ{word=w,start=i});
            }
            catalogues[h]=index;
        }
    }
    static void Trim() {
        var ranked=bank.OrderByDescending(p=>p.Value.priority).ToList();
        var selected=ranked.Take(pool/3).ToDictionary(p=>p.Key,p=>p.Value);
        if(rankedMode)foreach(var p in bank.OrderByDescending(x=>x.Value.path.Length).Take(pool/8))
            selected[p.Key]=p.Value;
        Dictionary<ulong,int> use=new Dictionary<ulong,int>();
        foreach(var p in ranked){
            if(selected.Count==pool)break;
            int n;use.TryGetValue(p.Value.inner,out n);
            if(n>=12 || selected.ContainsKey(p.Key))continue;
            selected.Add(p.Key,p.Value);use[p.Value.inner]=n+1;
        }
        foreach(var p in ranked){if(selected.Count==pool)break;selected[p.Key]=p.Value;}
        bank=selected;
        lower=rankedMode?minArm:Math.Max(minArm,bank.Values.Min(a=>a.path.Length)-14);
    }
    static bool Permitted(int n) {
        if(rankedMode)foreach(var entry in cuts[armSide])
            if(n>entry.Key && entry.Value.Contains(Hash(trace,1,entry.Key)))return false;
        return true;
    }
    static void Store(int n,int word,int start,int k,int join) {
        if(n<lower || !Permitted(n))return;
        ulong key=Hash(trace,0,n);
        if(bank.ContainsKey(key))return;
        int fit=0;
        if(rankedMode)foreach(int[] at in contacts){
            int keep=at[512];
            for(int j=1;j<n && keep>fit;j++)keep=Math.Min(keep,at[trace[j]]);
            fit=Math.Max(fit,keep);
        }
        int[] p=new int[n];Array.Copy(trace,p,n);
        bank[key]=new Arm{path=p,inner=Hash(p,0,Math.Min(n,12)),
            priority=n+fit+rng.NextDouble()*12,word=word,start=start,k=k,join=join};
        if(bank.Count>=pool*2)Trim();
    }
    static void Mark(int v,int change) {
        count[v]+=change;
        for(int d=0;d<9;d++)count[v^delta[d]]+=change;
    }
    static void Graft(Occ occurrence,int k,int[] mapping,int used,int pos,int n,int join,ref int branches) {
        var word=words[occurrence.word];int v=trace[n-1];
        while(pos<word.Length){
            int d=word[pos], mapped=mapping[d];
            if(mapped<0){
                int first=rng.Next(9);
                for(int i=0;i<9 && branches<mapLimit;i++){
                    mapped=(first+i)%9;
                    if((used&(1<<mapped))!=0)continue;
                    int w=v^(1<<mapped);
                    if(blocked[w])continue;
                    mapping[d]=mapped;trace[n]=w;
                    Graft(occurrence,k,mapping,used|(1<<mapped),pos+1,n+1,join,ref branches);
                    mapping[d]=-1;
                }
                if(n>=join+5)Store(n,occurrence.word,occurrence.start,k,join);
                return;
            }
            v^=1<<mapped;
            if(blocked[v])break;
            trace[n++]=v;pos++;
        }
        branches++;terminals++;
        if(n>=join+5)Store(n,occurrence.word,occurrence.start,k,join);
    }
    static void Query(int n,bool anchored) {
        if(!queried.Add(Hash(trace,0,n)))return;
        int offset=core.Length-1;
        for(int i=0;i<core.Length;i++)full[i]=armSide==0?core[core.Length-1-i]:core[i];
        Array.Copy(trace,1,full,core.Length,n-1);
        int end=offset+n-1;
        for(int i=0;i<end;i++){
            int v=full[i]^full[i+1],d=0;
            while(v>1){v>>=1;d++;}axis[i]=d;
        }
        for(int v=0;v<512;v++)blocked[v]=count[v]!=0;
        for(int h=0;h<lengths.Length;h++){
            int k=lengths[h];List<Occ> occ;
            if(k>end || !catalogues[h].TryGetValue(Key(axis,end-k,k),out occ))continue;
            matched++;
            int tries=Math.Min(occ.Count,anchored?occLimit*3:occLimit);
            int begin=rng.Next(occ.Count);
            int[] map=new int[9];
            for(int t=0;t<tries;t++){
                // A systematic sample spans all donors in catalogue order.
                Occ o=occ[(begin+(int)((long)t*occ.Count/tries))%occ.Count];
                for(int x=0;x<9;x++)map[x]=-1;
                int used=0;
                for(int j=0;j<k;j++){
                    int v=axis[end-k+j];map[words[o.word][o.start+j]]=v;used|=1<<v;
                }
                int branches=0;aligned++;
                Graft(o,k,map,used,o.start+k,n,n-1,ref branches);
            }
            // Shorter matches allow a different alignment at the same junction.
            if(!anchored && h>0)break;
        }
    }
    static void Prefix(int[] baseArm,int keep,int fresh) {
        Array.Clear(count,0,count.Length);
        for(int i=0;i<core.Length;i++)
            if(core[i]!=baseArm[0])Mark(core[i],1);
        trace[0]=baseArm[0];
        int n=1;
        for(int i=1;i<=keep;i++){
            if(count[baseArm[i]]!=0)return;
            Mark(trace[n-1],1);trace[n++]=baseArm[i];
        }
        for(int i=0;i<fresh;i++){
            int v=trace[n-1],first=rng.Next(9),best=-1;
            double bestScore=double.NegativeInfinity;
            for(int j=0;j<9;j++){
                int w=v^delta[(j+first)%9];if(count[w]!=0)continue;
                int onward=0;
                for(int e=0;e<9;e++)if((w^delta[e])!=v && count[w^delta[e]]==0)onward++;
                double score=rng.NextDouble()*6+onward;
                if(score>bestScore){bestScore=score;best=w;}
            }
            if(best<0)break;
            Mark(v,1);trace[n++]=best;
        }
        if(!Permitted(n))return;
        Store(n,-1,0,0,n-1);
        Query(n,fresh==0);
    }
    static void Main(string[] args) {
        Catalogue(args[0]);
        var input=File.ReadAllLines(args[1]);
        core=Array.ConvertAll(input[0].Split(' '),int.Parse);
        for(int i=1;i<input.Length;i++){
            var p=Array.ConvertAll(input[i].Split(' '),int.Parse);
            starters[p[0]].Add(p.Skip(1).ToArray());
        }
        queries=int.Parse(args[3]);occLimit=int.Parse(args[4]);mapLimit=int.Parse(args[5]);
        pool=int.Parse(args[6]);rng=new Random(int.Parse(args[7]));
        rankedMode=args.Length>8;
        if(rankedMode)foreach(string line in File.ReadLines(args[8])){
            int[] bits=Array.ConvertAll(line.Split(' '),int.Parse);
            int size=bits.Length-1;
            HashSet<ulong> set;
            if(!cuts[bits[0]].TryGetValue(size,out set))cuts[bits[0]].Add(size,set=new HashSet<ulong>());
            set.Add(Hash(bits,1,size));
        }
        using(var f=new StreamWriter(args[2]))for(armSide=0;armSide<2;armSide++){
            bank=new Dictionary<ulong,Arm>();queried=new HashSet<ulong>();
            minArm=armSide==0?9:15;lower=minArm;matched=0;aligned=0;terminals=0;
            contacts=new List<int[]>();
            if(rankedMode)foreach(int[] opp in starters[1-armSide]){
                int[] at=Enumerable.Repeat(opp.Length-1,513).ToArray();
                for(int j=1;j<opp.Length;j++){
                    int v=opp[j];at[v]=Math.Min(at[v],j-1);
                    for(int d=0;d<9;d++)at[v^delta[d]]=Math.Min(at[v^delta[d]],j-1);
                }
                contacts.Add(at);
            }
            foreach(var start in starters[armSide])
                for(int j=3;j<start.Length;j+=j<20?2:5)Prefix(start,j,0);
            for(int i=0;i<queries;i++){
                var start=starters[armSide][rng.Next(starters[armSide].Count)];
                int keep=rng.Next(4)==0?0:rng.Next(start.Length);
                Prefix(start,keep,1+rng.Next(15));
            }
            if(bank.Count>pool)Trim();
            foreach(Arm arm in bank.Values.OrderByDescending(x=>x.path.Length)){
                f.WriteLine(armSide+" "+arm.word+" "+arm.start+" "+arm.k+" "+arm.join+" "+
                    string.Join(" ",Array.ConvertAll(arm.path,v=>v.ToString())));
            }
            Console.WriteLine(armSide+" queries "+queried.Count+" index matches "+matched+
                              " mapped occurrences "+aligned+" branch ends "+terminals+" retained "+bank.Count);
        }
    }
}
