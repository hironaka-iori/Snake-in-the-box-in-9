using System;
using System.IO;
using System.Collections.Generic;
using System.Linq;

class AuditSupports {
    static int[] neighbours=new int[512], parity=new int[512], ports=new int[512],
                 degree=new int[512], vertices=new int[256], possible, axis=new int[512];
    static int[,] pairs=new int[512,512];
    static int size, opposite, serial, goal;
    static long[] counts;

    static void Change(int v) {
        for(int j=0;j<9;j++)neighbours[v^(1<<j)]^=1<<j;
    }
    static bool Inspect(int added,bool emit) {
        serial++;
        for(int i=0;i<size+added;i++)degree[vertices[i]]=ports[vertices[i]]=0;
        for(int z=0;z<512;z++)if(parity[z]==opposite) {
            int m=neighbours[z];
            if(m==0)continue;
            int a=m&-m, v=z^(1<<axis[a]);
            m^=a;
            if(m==0){ports[v]++;continue;}
            if((m&(m-1))!=0)continue;
            int w=z^(1<<axis[m]),low=Math.Min(v,w),hi=Math.Max(v,w);
            if(pairs[low,hi]==serial)continue;
            pairs[low,hi]=serial;degree[v]++;degree[w]++;
        }
        int capacityEnds=0,leaves=0,bad=0,endChoices=0;
        for(int i=0;i<size+added;i++) {
            int v=vertices[i],capacity=ports[v]+degree[v];
            if(capacity==0 || (capacity==1 && ++capacityEnds>2))return false;
            if(ports[v]>0)endChoices++;
            if(degree[v]==0)bad=10;
            if(degree[v]==1){leaves++;if(ports[v]==0)bad++;}
        }
        int need=goal-2*(size+added-1);
        if(emit && need<=2 && leaves<=2 && bad<10 && endChoices>=need && !(need==2 && bad>0))
            Console.WriteLine("S "+string.Join(",",vertices.Skip(size).Take(added)));
        return true;
    }
    static void Extend(int first,int added) {
        if(!Inspect(added,true))return;
        counts[added]++;
        for(int i=first;i<possible.Length;i++) {
            int x=possible[i];vertices[size+added]=x;
            Change(x);Extend(i+1,added+1);Change(x);
        }
    }
    static void Main(string[] args) {
        for(int j=0;j<9;j++)axis[1<<j]=j;
        for(int i=1;i<512;i++)parity[i]=parity[i>>1]^(i&1);
        goal=int.Parse(args[1]);
        foreach(string row in File.ReadLines(args[0])) {
            string[] f=row.Split(' ');
            int[] a=Array.ConvertAll(f[1].Split(','),int.Parse);size=a.Length;opposite=1-parity[a[0]];
            var selected=new HashSet<int>(a);
            var banned=f.Length==3?new HashSet<int>(Array.ConvertAll(f[2].Split(','),int.Parse)):new HashSet<int>();
            Array.Copy(a,vertices,size);foreach(int v in a)Change(v);
            Console.WriteLine("P "+f[0]);
            // Every descendant must survive with each one of its new vertices
            // inserted separately. Test all available sites, then combine survivors.
            var singles=new List<int>();
            for(int x=0;x<512;x++)if(parity[x]!=opposite && !selected.Contains(x) && !banned.Contains(x)){
                vertices[size]=x;Change(x);
                if(Inspect(1,false))singles.Add(x);
                Change(x);
            }
            possible=singles.ToArray();counts=new long[257];Extend(0,0);
            Console.WriteLine("F "+string.Join(",",counts.Take(Math.Max(1,Array.FindLastIndex(counts,v=>v>0)+1))));
            foreach(int v in a)Change(v);
        }
    }
}
