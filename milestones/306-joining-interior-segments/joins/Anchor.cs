using System;
using System.IO;
using System.Linq;

partial class Replay {
    public static void Anchors(string[] args) {
        n=int.Parse(args[2]);size=1<<n;target=int.Parse(args[3]);limit=int.Parse(args[4]);record=limit-2;
        int blockSize=int.Parse(args[6]);string folder=args[7];
        var paths=File.ReadAllLines(args[0]).Select(s=>Array.ConvertAll(s.Split(','),int.Parse)).ToArray();
        archive=new System.Collections.Generic.HashSet<string>(File.ReadAllLines(args[1]));
        for(int v=1;v<size;v++)weight[v]=weight[v>>1]+(v&1);
        for(int i=0;i<64;i++)lowBit[(int)(((1UL<<i)*0x03f79d71b4cb0a89UL)>>58)]=i;
        foreach(int cut in Array.ConvertAll(args[5].Split(','),int.Parse)) {
            leftLength=cut;rightLength=target-cut;
            string prefix=Path.Combine(folder,cut.ToString("D3"));
            if(File.Exists(prefix+".txt"))continue;
            var small=Segments(paths,cut,false).OrderBy(s=>s,StringComparer.Ordinal).ToArray();
            var large=Segments(paths,target-cut,false).OrderBy(s=>s,StringComparer.Ordinal).ToArray();
            pairs=placements=shellPass=candidates=nodes=allPairs=radialIndexSurvivors=expanded=freeVisits=0;
            resets=0;high.Clear();doneCores.Clear();Array.Clear(matched,0,513);Array.Clear(fresh,0,513);
            using(words=new StreamWriter(prefix+".paths")) {
                for(int lo=0;lo<small.Length && !winner;lo+=blockSize) {
                    var moving=small.Skip(lo).Take(blockSize).Select(s=>new Arm(s)).ToArray();
                    var index=new ShellIndex(moving);
                    int[] unrestricted=new int[moving.Length];
                    foreach(string s in large) {
                        index.Match(new Arm(s),moving,unrestricted);
                        if(winner)break;
                    }
                    Console.WriteLine(cut+" "+Math.Min(lo+blockSize,small.Length)+"/"+small.Length+
                        " placements "+placements+" visits "+freeVisits+" high "+high.Count);
                }
            }
            if(shellPass!=pairs || pairs!=radialIndexSurvivors)throw new Exception("Radial count");
            if(!winner && allPairs!=(long)small.Length*large.Length)throw new Exception("Pair coverage");
            File.WriteAllLines(prefix+".pending",new[]{
                String.Join(" ",new long[]{cut,target-cut,small.Length,large.Length,allPairs,shellPass,candidates,nodes,placements,expanded,resets,freeVisits}),
                String.Join(" ",matched.Skip(record).Take(3)),String.Join(" ",fresh.Skip(record).Take(3))});
            File.Move(prefix+".pending",prefix+".txt");
            if(winner)break;
        }
    }
}
class AnchorMain { static void Main(string[] args){Replay.Anchors(args);} }
