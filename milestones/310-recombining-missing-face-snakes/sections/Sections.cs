using System;
using System.IO;
using System.Collections.Generic;
using System.Linq;

class Sections {
    static int[] Axes(int mask,int dimension) {
        return Enumerable.Range(0,dimension).Where(i=>(mask&(1<<i))!=0).ToArray();
    }
    static int Pack(int v,int[] axes) {
        int w=0;
        for(int i=0;i<axes.Length;i++)w|=((v>>axes[i])&1)<<i;
        return w;
    }
    static void Main(string[] args) {
        int dimension=int.Parse(args[0]),n=1<<dimension;
        var masks=new HashSet<uint>(File.ReadAllLines(args[2]).Select(uint.Parse));
        int[][] paths=File.ReadAllLines(args[1]).Select(r=>Array.ConvertAll(r.Split(','),int.Parse)).ToArray();
        int[] pop=new int[n],projection=new int[n];
        for(int x=1;x<n;x++)pop[x]=pop[x>>1]+(x&1);
        uint[] buckets=new uint[n];
        long total=0;
        using(var o=new StreamWriter(args[3])) {
            for(int mask=1;mask<n;mask++)if(pop[mask]==5){
                int[] axes=Axes(mask,dimension);
                for(int x=0;x<n;x++)projection[x]=Pack(x,axes);
                var fixedValues=Enumerable.Range(0,n).Where(x=>(x&mask)==0).ToArray();
                for(int i=0;i<paths.Length;i++){
                    foreach(int b in fixedValues)buckets[b]=0;
                    foreach(int v in paths[i])buckets[v&~mask]|=1U<<projection[v];
                    foreach(int b in fixedValues)if(masks.Contains(buckets[b])) {
                        total++;o.WriteLine(i+" "+mask+" "+b+" "+buckets[b]);
                    }
                }
            }
        }
        Console.WriteLine(paths.Length+" paths, "+total+" marked five-faces");
    }
}
