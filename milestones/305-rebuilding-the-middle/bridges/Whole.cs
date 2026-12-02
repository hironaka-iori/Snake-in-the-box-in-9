using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

partial class Replay {
    static int maxShort;
    public static void Whole(string[] args) {
        n=9;size=512;target=192;least=int.Parse(args[1]);
        int blockSize=int.Parse(args[2]),first=int.Parse(args[3]),last=int.Parse(args[4]);
        string folder=args[5];
        int[][] paths=File.ReadAllLines(args[0]).Select(s=>Array.ConvertAll(s.Split(','),int.Parse)).ToArray();
        for(int i=1;i<size;i++)weight[i]=weight[i>>1]+(i&1);
        for(int i=0;i<64;i++)lowBit[(int)(((1UL<<i)*0x03f79d71b4cb0a89UL)>>58)]=i;
        Func<int,string[]> bank=length=>{
            var seen=new HashSet<string>();
            foreach(int[] q in paths)for(int i=0;i+length<q.Length;i++){
                seen.Add(Normal(q,i,i+length));seen.Add(Normal(q,i+length,i));
            }
            return seen.OrderBy(s=>s,StringComparer.Ordinal).ToArray();
        };
        bool symmetric=least==target-least;
        string[] small=bank(least),large=symmetric?small:bank(target-least);
        int blocks=(small.Length+blockSize-1)/blockSize;
        File.WriteAllText(Path.Combine(folder,"size.txt"),small.Length+" "+large.Length+" "+blocks);
        for(int block=first;block<blocks && block<=last;block++){
            string filename=Path.Combine(folder,"block-"+block.ToString("D4")+".txt");
            if(File.Exists(filename))continue;
            int from=block*blockSize,to=Math.Min(small.Length,from+blockSize);
            Arm[] shortArms=small.Skip(from).Take(to-from).Select(s=>new Arm(s)).ToArray();
            var index=new ShellIndex(shortArms);
            int[] unrestricted=new int[shortArms.Length];centralAxis=0;
            long expected=0;allPairs=0;pairs=0;radialIndexSurvivors=0;shellPass=0;candidates=0;nodes=0;placements=0;
            shapes.Clear();
            using(words=new StreamWriter(filename+".paths",false)){
                for(int j=symmetric?from:0;j<large.Length;j++){
                    maxShort=symmetric?Math.Min(j-from+1,to-from):to-from;
                    expected+=maxShort;
                    index.Match(new Arm(large[j]),shortArms,unrestricted);
                    if(placements>0)break;
                }
            }
            if(placements==0)File.Delete(filename+".paths");
            if(expected!=allPairs || radialIndexSurvivors!=pairs || pairs!=shellPass)
                throw new Exception("Incomplete census accounting");
            File.WriteAllText(filename+".pending",String.Join(" ",new long[]{from,to,allPairs,shellPass,candidates,nodes,placements}));
            File.Move(filename+".pending",filename);
            if(placements>0)return;
        }
    }
}
class WholeEntry { static void Main(string[] args){Replay.Whole(args);} }
