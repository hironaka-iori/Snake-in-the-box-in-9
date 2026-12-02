using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

partial class Replay {
    static int width, centralAxis, archivedPreceding;
    static long allPairs, radialIndexSurvivors, rightExtensionPrunes;
    // Return the possible immediately preceding axes of each normalised arm.
    // An axis absent from the arm has the common index 'rank'.
    static Dictionary<string,int> PrecedingAxes(int[][] paths,int length) {
        var result=new Dictionary<string,int>();
        foreach(int[] q in paths)for(int i=0;i+length<q.Length;i++){
            AddPreceding(result,q,i,i+length);
            AddPreceding(result,q,i+length,i);
        }
        return result;
    }
    static void AddPreceding(Dictionary<string,int> result,int[] path,int first,int last) {
        string w=Normal(path,first,last);int field;
        result.TryGetValue(w,out field);
        int step=last>first?1:-1,next=first-step;
        if(next>=0 && next<path.Length){
            int flip=path[first]^path[next],j=first,axis=-1;
            while(j!=last){
                if((path[j]^path[j+step])==flip){axis=w[Math.Abs(j-first)]-'0';break;}
                j+=step;
            }
            if(axis<0)axis=w.Max(c=>c-'0')+1;
            field|=1<<axis;
        }
        result[w]=field;
    }

    // Each row represents a single distance-shell inequality simultaneously
    // for all short-arm shapes. A surviving bit satisfies both directions in
    // all nine shells, just as in the scalar radial compatibility conditions.
    class ShellIndex {
        readonly ulong[][][] masks;
        readonly int[][] population;
        readonly ulong[][] selected;
        readonly int[] frequencies,cols;
        readonly int wordsPerRow;
        public ShellIndex(Arm[] shortArms) {
            int count=shortArms.Length;
            wordsPerRow=(count+63)/64;
            masks=new ulong[2*n][][];
            population=new int[2*n][];
            frequencies=new int[2*n];cols=new int[2*n];selected=new ulong[2*n][];
            for(int c=0;c<2*n;c++){
                masks[c]=new ulong[128][];population[c]=new int[128];
                for(int t=0;t<128;t++)masks[c][t]=new ulong[wordsPerRow];
                for(int i=0;i<count;i++){
                    int d=c/2+1;
                    int value=c%2==0?shortArms[i].demand.At(d):shortArms[i].room.At(d);
                    masks[c][value][i>>6]|=1UL<<(i&63);
                    ++population[c][value];
                }
                int inc=c%2==0?1:-1;
                for(int t=inc==1?1:126;t>=0 && t<128;t+=inc){
                    for(int i=0;i<wordsPerRow;i++)masks[c][t][i]|=masks[c][t-inc][i];
                    population[c][t]+=population[c][t-inc];
                }
            }
        }
        public void Match(Arm longer,Arm[] shorter,int[] preceding) {
            allPairs+=shorter.Length;
            for(int c=0;c<2*n;c++){
                int d=c/2+1;
                int value=c%2==0?longer.room.At(d):longer.demand.At(d);
                selected[c]=masks[c][value];frequencies[c]=population[c][value];
                if(frequencies[c]==0)return;
                int j=c;
                while(j>0 && frequencies[cols[j-1]]>frequencies[c]){cols[j]=cols[j-1];--j;}
                cols[j]=c;
            }
            for(int i=0;i<wordsPerRow;i++){
                ulong mask=selected[cols[0]][i];
                for(int c=1;mask!=0 && c<2*n;c++)mask&=selected[cols[c]][i];
                while(mask!=0){
                    ulong bit=mask&(~mask+1UL);
                    int index=(i<<6)+lowBit[(int)((bit*0x03f79d71b4cb0a89UL)>>58)];
                    ++radialIndexSurvivors;archivedPreceding=preceding[index];
                    Join(longer,shorter[index]);mask^=bit;
                    if(placements!=0)return;
                }
            }
        }
    }
    static int[] lowBit=new int[64];
    static bool ExtraFresh(Arm b,int used) {
        return (used&(1<<centralAxis))==0 && (archivedPreceding&(1<<b.rank))!=0;
    }
    static void Extend(Arm donor,int preceding,int[] prefix,int depth,HashSet<string> result) {
        if(depth==width) {
            int[] p=prefix.Reverse().Concat(donor.p.Skip(1)).ToArray();
            result.Add(Normal(p,0,p.Length-1));return;
        }
        int tip=prefix[depth];
        for(int axis=0;axis<n;axis++){
            if(depth==0 && (preceding&(1<<Math.Min(axis,donor.rank)))!=0)continue;
            int v=tip^(1<<axis);
            if(donor.taboo[v])continue;
            bool fits=true;
            for(int i=0;i<depth;i++)if(weight[v^prefix[i]]<=1){fits=false;break;}
            if(!fits)continue;
            prefix[depth+1]=v;Extend(donor,preceding,prefix,depth+1,result);
        }
    }
    public static void TightBridge(string[] args){
        n=9;size=1<<n;target=192;width=int.Parse(args[1]);
        int first=int.Parse(args[2]),last=int.Parse(args[3]);string folder=args[4];
        int[][] paths=File.ReadAllLines(args[0]).Select(s=>Array.ConvertAll(s.Split(','),int.Parse)).ToArray();
        for(int i=1;i<size;i++)weight[i]=weight[i>>1]+(i&1);
        for(int i=0;i<64;i++)lowBit[(int)(((1UL<<i)*0x03f79d71b4cb0a89UL)>>58)]=i;
        for(least=first;least<=last;least++){
            string dest=Path.Combine(folder,least.ToString("D2")+".txt");
            if(File.Exists(dest))continue;
            int longer=target-width-least;
            var indexShort=PrecedingAxes(paths,least);
            var shortWords=indexShort.Keys.OrderBy(w=>w,StringComparer.Ordinal).ToArray();
            var shorter=shortWords.Select(w=>new Arm(w)).ToArray();
            var preceding=shortWords.Select(w=>indexShort[w]).ToArray();
            var index=new ShellIndex(shorter);
            var authorities=longer==least?indexShort:PrecedingAxes(paths,longer);
            int built=0;pairs=0;placements=0;shellPass=0;candidates=0;nodes=0;allPairs=0;
            radialIndexSurvivors=0;rightExtensionPrunes=0;shapes.Clear();
            using(words=new StreamWriter(dest+".paths",false)){
                foreach(var item in authorities){
                    var donor=new Arm(item.Key);
                    var extended=new HashSet<string>();
                    Extend(donor,item.Value,new int[width+1],0,extended);
                    foreach(string w in extended) {
                        ++built;var a=new Arm(w);
                        centralAxis=w[0]-'0';
                        index.Match(a,shorter,preceding);
                        if(placements>0)break;
                    }
                    if(placements>0)break;
                }
            }
            if(placements==0)File.Delete(dest+".paths");
            if(pairs!=radialIndexSurvivors || shellPass!=pairs || allPairs!=(long)built*shorter.Length)
                throw new Exception("Inconsistent shell or pair count");
            var fields=new long[]{least,longer,shorter.Length,authorities.Count,built,allPairs,shellPass,candidates,nodes,placements,rightExtensionPrunes};
            File.WriteAllText(dest+".pending",String.Join(" ",fields));File.Move(dest+".pending",dest);
            if(placements!=0)return;
        }
    }
}
class TightEntry { static void Main(string[] args){Replay.TightBridge(args);} }
