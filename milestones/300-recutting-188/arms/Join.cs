using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

// Glue two induced paths at their common origin, allowing every permutation
// of the nine ambient coordinates for the moving arm.
class Join {
    class Arm {
        public int[] q;
        public int[][] layers;
        public bool[] forbidden=new bool[512];
        public int[] need=new int[10],available=new int[10];
        public int[,] occupiedColumn=new int[9,10],freeColumn=new int[9,10];
        public int rank;
        public Arm(int[] sites){
            q=sites;
            if(q[0]!=0)throw new Exception("The centre must be the origin");
            foreach(int u in q)forbidden[u]=true;
            foreach(int u in q.Skip(1))for(int j=0;j<9;j++)forbidden[u^(1<<j)]=true;
            var groups=Enumerable.Range(0,9).Select(i=>new List<int>()).ToArray();
            foreach(int u in q.Skip(1)){
                int d=0;while((2<<d)<=u)++d;
                rank=Math.Max(rank,d+1);groups[d].Add(u);
                ++need[weight[u]];
                for(int j=0;j<9;j++)if((u&(1<<j))!=0)++occupiedColumn[j,weight[u]];
            }
            for(int u=1;u<512;u++)if(!forbidden[u]){
                ++available[weight[u]];
                for(int j=0;j<9;j++)if((u&(1<<j))!=0)++freeColumn[j,weight[u]];
            }
            layers=groups.Select(g=>g.ToArray()).ToArray();
        }
    }
    static readonly int[] map=new int[512],axes=new int[9],options=new int[9],weight=new int[512];
    static long nodes,pairs;
    static bool Find(Arm fixedArm,Arm moving,int depth,int used){
        nodes++;
        if(depth==moving.rank)return true;
        int half=1<<depth;
        for(int j=0;j<9;j++)if((used&(1<<j))==0 && (options[depth]&(1<<j))!=0){
            bool ok=true;
            foreach(int u in moving.layers[depth])if(fixedArm.forbidden[map[u-half]^(1<<j)]){ok=false;break;}
            if(!ok)continue;
            for(int v=0;v<half;v++)map[half+v]=map[v]^(1<<j);
            axes[depth]=j;
            if(Find(fixedArm,moving,depth+1,used|(1<<j)))return true;
        }
        return false;
    }
    static bool Fits(Arm a,Arm b){
        for(int d=1;d<=9;d++)if(b.need[d]>a.available[d] || a.need[d]>b.available[d])return false;
        for(int j=0;j<b.rank;j++){
            int choices=0;
            for(int k=0;k<9;k++){
                bool ok=true;
                for(int d=1;d<=9;d++){
                    int demand=b.occupiedColumn[j,d],capacity=a.freeColumn[k,d];
                    if(demand>capacity || b.need[d]-demand>a.available[d]-capacity){ok=false;break;}
                    demand=a.occupiedColumn[k,d];capacity=b.freeColumn[j,d];
                    if(demand>capacity || a.need[d]-demand>b.available[d]-capacity){ok=false;break;}
                }
                if(ok)choices|=1<<k;
            }
            if(choices==0)return false;
            options[j]=choices;
        }
        return Find(a,b,0,0);
    }
    static void Main(string[] args){
        for(int u=1;u<512;u++)weight[u]=weight[u>>1]+(u&1);
        var arms=File.ReadLines(args[0]).Select(line=>new Arm(Array.ConvertAll(line.Split(','),int.Parse))).ToArray();
        int first=int.Parse(args[1]),end=int.Parse(args[2]),jFirst=int.Parse(args[3]),jEnd=int.Parse(args[4]);
        bool symmetric=args[5]=="symmetric";
        for(int i=first;i<end;i++){
            for(int j=jFirst;j<jEnd;j++){
                if(symmetric && j<i)continue;
                ++pairs;
                if(!Fits(arms[i],arms[j]))continue;
                var q=arms[i].q.Reverse().Concat(arms[j].q.Skip(1).Select(u=>map[u]));
                Console.WriteLine("PATH "+i+" "+j+" "+string.Join(",",axes.Take(arms[j].rank))+" "+string.Join(",",q));
                Console.WriteLine("STOP "+pairs+" "+nodes);return;
            }
        }
        Console.WriteLine("DONE "+pairs+" "+nodes);
    }
}
