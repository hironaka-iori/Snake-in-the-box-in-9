using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;
partial class Replay {
    public static void Import(string[] a){
        n=9;size=512;leftLength=int.Parse(a[3]);rightLength=int.Parse(a[4]);target=leftLength+rightLength;
        limit=192;record=int.Parse(a[5]);
        for(int v=1;v<size;v++)weight[v]=weight[v>>1]+(v&1);
        for(int i=0;i<64;i++)lowBit[(int)(((1UL<<i)*0x03f79d71b4cb0a89UL)>>58)]=i;
        string[] rare=File.ReadAllLines(a[0]);
        int[][] bank=File.ReadAllLines(a[1]).Select(s=>Array.ConvertAll(s.Split(','),int.Parse)).ToArray();
        string[] imported=Segments(bank,rightLength,false).OrderBy(s=>s,StringComparer.Ordinal).ToArray();
        archive=new HashSet<string>(File.ReadAllLines(a[2]));
        using(words=new StreamWriter(a[6])){
            for(int k=0;k<rare.Length && !winner;k+=1600){
                var move=rare.Skip(k).Take(1600).Select(w=>new Arm(w)).ToArray();var index=new ShellIndex(move);
                int[] unused=new int[move.Length];
                foreach(string w in imported){
                    index.Match(new Arm(w),move,unused);if(winner)break;
                }
            }
        }
        if(!winner && allPairs!=(long)rare.Length*imported.Length)throw new Exception("unprocessed arm pairs");
        if(pairs!=shellPass || pairs!=radialIndexSurvivors)throw new Exception("radial check");
        File.WriteAllLines(a[7],new[]{String.Join(" ",new long[]{rare.Length,imported.Length,allPairs,shellPass,candidates,nodes,placements,expanded,resets,freeVisits,winner?1:0}),
            String.Join(" ",matched.Skip(record).Take(193-record)),String.Join(" ",fresh.Skip(record).Take(193-record))});
    }
}
class ImportMain {static void Main(string[] args){Replay.Import(args);}}
