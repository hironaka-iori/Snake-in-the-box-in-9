using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

// Enumerate all parity supersets that pass necessary conditions monotone under
// further insertions. Each potential opposite vertex already touches the base.
class Dominating {
    static int[][] touches;
    static int[] singletons, pairs;
    static int[] load, score, pool, owner, inserted, capacity, indices;
    static int[] original;
    static int length, target;
    static long nodes;
    static int[,] seenPair;
    static int stamp;
    static long[] sizes=new long[256];

    static bool Possible(int depth) {
        ++stamp;
        foreach(int v in original) capacity[v]=0;
        for(int i=0;i<depth;i++) capacity[inserted[i]]=0;
        foreach(int t in pairs) if(load[t]==0) {
            int u=Math.Min(touches[t][0],touches[t][1]),v=Math.Max(touches[t][0],touches[t][1]);
            if(seenPair[u,v]==stamp) continue;
            seenPair[u,v]=stamp;capacity[u]++;capacity[v]++;
        }
        foreach(int t in singletons) {
            if(load[t]>1)continue;
            int u=touches[t][0];
            if(load[t]==0){capacity[u]++;continue;}
            int v=owner[t];
            if(seenPair[u,v]==stamp)continue;
            seenPair[u,v]=stamp;capacity[u]++;capacity[v]++;
        }
        int ends=0;
        foreach(int v in original) {
            if(capacity[v]==0)return false;
            if(capacity[v]==1 && ++ends>2)return false;
        }
        for(int i=0;i<depth;i++) {
            int v=inserted[i];
            if(capacity[v]==0)return false;
            if(capacity[v]==1 && ++ends>2)return false;
        }
        return true;
    }

    static void Visit(int first,int depth) {
        nodes++;
        if(!Possible(depth))return;
        sizes[depth]++;
        if(2*(length+depth)>=target) {
            Console.WriteLine("S "+string.Join(",",inserted.Take(depth)));
        }
        for(int i=first;i<pool.Length;i++) {
            int x=pool[i];inserted[depth]=x;
            foreach(int j in indices) {int t=x^(1<<j);load[t]++;owner[t]^=x;}
            Visit(i+1,depth+1);
            foreach(int j in indices) {int t=x^(1<<j);load[t]--;owner[t]^=x;}
        }
    }

    static void Main(string[] args) {
        target=int.Parse(args[1]);
        indices=Enumerable.Range(0,9).ToArray();
        foreach(string row in File.ReadLines(args[0])) {
            string[] col=row.Split(' '); original=Array.ConvertAll(col[1].Split(','),int.Parse);
            length=original.Length;
            var baseSet=new HashSet<int>(original);
            touches=Enumerable.Range(0,512).Select(v=>indices.Select(j=>v^(1<<j)).Where(baseSet.Contains).ToArray()).ToArray();
            int[] opposite=Enumerable.Range(0,512).Where(v=>touches[v].Length>0).ToArray();
            if(opposite.Length!=256) throw new InvalidDataException("Support does not dominate");
            singletons=opposite.Where(t=>touches[t].Length==1).ToArray();
            pairs=opposite.Where(t=>touches[t].Length==2).ToArray();
            score=new int[512];foreach(int t in singletons) foreach(int j in indices) score[t^(1<<j)]++;
            pool=Enumerable.Range(0,512).Where(x=>!baseSet.Contains(x) && score[x]>0).OrderByDescending(x=>score[x]).ThenBy(x=>x).ToArray();
            owner=new int[512];load=new int[512];capacity=new int[512];inserted=new int[256];seenPair=new int[512,512];stamp=0;
            Console.WriteLine("P "+col[0]+" "+singletons.Length+" "+pool.Length);
            Array.Clear(sizes,0,sizes.Length);nodes=0;Visit(0,0);
            Console.WriteLine("F "+nodes+" "+string.Join(",",sizes.Take(Array.FindLastIndex(sizes,v=>v>0)+1)));
        }
    }
}
