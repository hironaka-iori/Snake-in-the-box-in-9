using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

class Transplant {
    class Location {
        public int Axis,Other,Cut,Removed;
        public int[] Walk;
        public bool[] Left=new bool[256],Right=new bool[256],End=new bool[256];
        public Location(int[] w,int cut,int removed,int a,int b){
            Walk=w;Cut=cut;Removed=removed;Axis=a;Other=b;
            int j=cut+removed,e=1<<a;
            bool[] prefix=new bool[256],suffix=new bool[256];
            for(int t=0;t<=cut;t++)prefix[w[t]^w[cut]]=true;
            for(int t=j;t<w.Length;t++)suffix[w[t]^w[j]]=true;
            for(int v=0;v<256;v++){Left[v]=!prefix[v^e];Right[v]=!suffix[v^e];}
            var p=Enumerable.Range(0,256).Where(v=>prefix[v]).ToArray();
            var s=Enumerable.Range(0,256).Where(v=>suffix[v]).ToArray();
            for(int v=0;v<256;v++)End[v]=true;
            foreach(int x in p)foreach(int y in s)End[x^y^e]=false;
        }
    }
    static bool Next(int[] p){
        int i=p.Length-2;while(i>=0 && p[i]>=p[i+1])i--;if(i<0)return false;
        int j=p.Length-1;while(p[j]<=p[i])j--;int t=p[i];p[i]=p[j];p[j]=t;
        Array.Reverse(p,i+1,p.Length-i-1);return true;
    }
    public static void Main(string[] args){
        int[] host=File.ReadAllText(args[0]).Trim().Split(',').Select(int.Parse).ToArray();
        int[][] guests=File.ReadLines(args[1]).Select(l=>l.Split(',').Select(int.Parse).ToArray()).ToArray();
        int k=int.Parse(args[3]);
        var cuts=args[4].Split(',').Select(int.Parse).ToArray();
        var locations=new List<Location>();
        for(int a=0;a<9;a++)for(int b=a+1;b<9;b++){
            int[] w=host.Select(v=>((v&((1<<b)-1))|((v>>(b+1))<<b))^(((v>>b)&1)<<a)).ToArray();
            foreach(int i in cuts)locations.Add(new Location(w,i,k,a,b));
        }
        int groups=(locations.Count+63)/64,entries=groups*256;
        var left=new ulong[entries];var right=new ulong[entries];var end=new ulong[entries];
        for(int i=0;i<locations.Count;i++)for(int v=0;v<256;v++){
            int h=(i>>6)*256+v;ulong bit=1UL<<(i%64);var loc=locations[i];
            if(loc.Left[v])left[h]|=bit;if(loc.Right[v])right[h]|=bit;if(loc.End[v])end[h]|=bit;
        }
        int[] perm=Enumerable.Range(0,8).ToArray(),map=new int[256],low=new int[256];
        for(int b=0;b<8;b++)low[1<<b]=b;
        int e=guests[0].Length-1;
        // The two sites next to the roots have one permitted consecutive
        // contact each. Leave them to the exact lift solver.
        int[] order=Enumerable.Range(2,Math.Max(0,e-3)).OrderBy(i=>(i*67)%(e+1)).ToArray();
        int[] lmap=new int[order.Length],rmap=new int[order.Length];
        long passed=0,total=0;int permutations=0;
        using(var output=new StreamWriter(args[2])){
            do{
                permutations++;for(int v=1;v<256;v++)map[v]=map[v&(v-1)]|(1<<perm[low[v&-v]]);
                for(int g=0;g<guests.Length;g++){
                    int[] guest=guests[g];int delta=map[guest[e]];
                    for(int i=0;i<order.Length;i++){lmap[i]=map[guest[order[i]]];rmap[i]=lmap[i]^delta;}
                    for(int block=0;block<groups;block++){
                        int pos=block*256;ulong bits=end[pos+delta];
                        for(int i=0;bits!=0 && i<order.Length;i++)
                            bits&=left[pos+lmap[i]] & right[pos+rmap[i]];
                        for(int b=0;bits!=0;b++,bits>>=1)if((bits&1)!=0){
                            var loc=locations[block*64+b];int i=loc.Cut,j=i+k;int[] w=loc.Walk;
                            int shift=w[i]^delta^w[j];
                            var word=w.Take(i+1).Concat(guest.Skip(1).Take(e-1).Select(v=>w[i]^map[v]))
                                .Concat(w.Skip(j).Select(v=>v^shift)).ToArray();
                            passed++;var q=Fold.Lift(word,loc.Axis);if(q==null)continue;
                            total++;if(total<=8)output.WriteLine(g+" "+loc.Axis+" "+loc.Other+" "+i+" "+string.Join(",",perm)+" "+string.Join(",",q));
                        }
                    }
                }
            }while(Next(perm));
        }
        Console.WriteLine(permutations+" "+locations.Count+" "+passed+" "+total);
    }
}
