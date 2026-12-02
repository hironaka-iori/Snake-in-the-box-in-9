using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

class ParityExtensions {
    static int[] vertices=new int[256], neighbourAxes=new int[512], population=new int[512], axis=new int[512];
    static int[] peers=new int[9], candidates;
    static long[] feasible;
    static long branches;
    static int original, target;

    static int Parity(int v) {return population[v]%2;}
    static void Toggle(int v) {
        for(int j=0;j<9;j++)neighbourAxes[v^(1<<j)]^=1<<j;
    }
    static bool DegreeCondition(int size) {
        int ends=0;
        for(int i=0;i<size;i++) {
            int v=vertices[i],degree=0,nPeers=0;
            for(int j=0;j<9 && degree<2;j++) {
                int w=v^(1<<j), mask=neighbourAxes[w], contacts=population[mask];
                if(contacts==1){degree++;continue;}
                if(contacts!=2)continue;
                int u=w^(1<<axis[mask^(1<<j)]);
                bool seen=false;
                for(int k=0;k<nPeers;k++)if(peers[k]==u)seen=true;
                if(!seen){peers[nPeers++]=u;degree++;}
            }
            if(degree==0 || (degree==1 && ++ends>2))return false;
        }
        return true;
    }
    static void Search(int size,int first) {
        branches++;
        if(!DegreeCondition(size))return;
        feasible[size-original]++;
        if(2*size>=target)Console.WriteLine("S "+string.Join(",",vertices.Skip(original).Take(size-original)));
        for(int i=first;i<candidates.Length;i++) {
            int v=candidates[i];vertices[size]=v;
            Toggle(v);Search(size+1,i+1);Toggle(v);
        }
    }
    static void Main(string[] args) {
        for(int i=1;i<512;i++)population[i]=population[i>>1]+(i&1);
        for(int j=0;j<9;j++)axis[1<<j]=j;
        target=int.Parse(args[1]);
        foreach(string line in File.ReadLines(args[0])) {
            string[] fields=line.Split(' ');
            int[] baseSet=Array.ConvertAll(fields[1].Split(','),int.Parse);
            original=baseSet.Length;
            int parity=Parity(baseSet[0]);
            Array.Copy(baseSet,vertices,original);
            var occupied=new HashSet<int>(baseSet);
            foreach(int v in baseSet)Toggle(v);
            int neutral=0,single=0;
            for(int w=0;w<512;w++)if(Parity(w)!=parity) {
                int n=population[neighbourAxes[w]];
                if(n==0)neutral++;if(n==1)single++;
            }
            var pool=new List<int>();
            for(int x=0;x<512;x++)if(Parity(x)==parity && !occupied.Contains(x)) {
                for(int j=0;j<9;j++)if(population[neighbourAxes[x^(1<<j)]]<2){pool.Add(x);break;}
            }
            candidates=pool.ToArray();feasible=new long[257];branches=0;
            Console.WriteLine("P "+fields[0]+" "+neutral+" "+single+" "+candidates.Length);
            Search(original,0);
            Console.WriteLine("F "+branches+" "+string.Join(",",feasible.Take(Math.Max(1,Array.FindLastIndex(feasible,n=>n>0)+1))));
            foreach(int v in baseSet)Toggle(v);
        }
    }
}
