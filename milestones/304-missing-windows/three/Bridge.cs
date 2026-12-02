using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

partial class Replay {
    static int width;
    static void GrowBridge(Arm donor,int[] prefix,int depth,HashSet<string> result) {
        if(depth==width) {
            var p=prefix.Reverse().Concat(donor.p.Skip(1)).ToArray();
            result.Add(Normal(p,0,p.Length-1));return;
        }
        int tip=prefix[depth];
        for(int axis=0;axis<n;axis++){
            int v=tip^(1<<axis);
            // All old donor sites and neighbours of its non-root sites are taboo.
            if(donor.taboo[v])continue;
            bool ok=true;
            // The contact with the previous new tip is the required path edge.
            for(int i=0;i<depth;i++)if(weight[v^prefix[i]]<=1){ok=false;break;}
            if(!ok)continue;
            prefix[depth+1]=v;GrowBridge(donor,prefix,depth+1,result);
        }
    }
    public static void Bridges(string[] args) {
        n=int.Parse(args[1]);size=1<<n;target=int.Parse(args[2]);width=int.Parse(args[3]);
        int first=int.Parse(args[4]),end=int.Parse(args[5]);string folder=args[6];
        var paths=File.ReadAllLines(args[0]).Select(s=>Array.ConvertAll(s.Split(','),int.Parse)).ToArray();
        for(int u=1;u<size;u++)weight[u]=weight[u>>1]+(u&1);
        for(least=first;least<=end;least++){
            string dest=Path.Combine(folder,least.ToString("D2")+".txt");
            if(File.Exists(dest))continue;
            int longer=target-width-least;
            var shorter=Bank(paths,least);var donors=least==longer?shorter:Bank(paths,longer);
            int built=0;long examined=0;shapes.Clear();pairs=0;placements=0;shellPass=0;candidates=0;nodes=0;
            using(words=new StreamWriter(dest+".paths",false)){
                foreach(Arm donor in donors) {
                    var extended=new HashSet<string>();
                    GrowBridge(donor,new int[width+1],0,extended);
                    foreach(string w in extended) {
                        ++built;
                        var a=new Arm(w);
                        foreach(Arm b in shorter) {
                            ++examined;Join(a,b);
                            if(placements>0)break;
                        }
                        if(placements>0)break;
                    }
                    if(placements>0)break;
                }
            }
            if(placements==0)File.Delete(dest+".paths");
            long[] numbers={least,longer,shorter.Length,donors.Length,built,pairs,shellPass,candidates,nodes,placements};
            if(pairs!=examined || (placements==0 && pairs!=(long)built*shorter.Length))throw new Exception("Pair accounting");
            File.WriteAllText(dest+".pending",String.Join(" ",numbers));
            File.Move(dest+".pending",dest);
            if(placements!=0 && n==9)return;
        }
    }
}

class BridgeMain {
    static void Main(string[] args) { Replay.Bridges(args); }
}
