using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;
class Presence {
    static void Main(string[] args){
        var desired=new HashSet<uint>(File.ReadAllLines(args[1]).Select(uint.Parse));int n=9,size=512;
        int[] pop=new int[size];for(int i=1;i<size;i++)pop[i]=pop[i>>1]+(i&1);
        var paths=File.ReadAllLines(args[0]).Select(s=>Array.ConvertAll(s.Split(','),int.Parse)).ToArray();
        using(var o=new StreamWriter(args[2])){
            int[] label=new int[size];uint[] bins=new uint[size];
            for(int axes=0;axes<size;axes++)if(pop[axes]==5){
                int[] ab=Enumerable.Range(0,n).Where(a=>(axes&(1<<a))!=0).ToArray();
                for(int v=0;v<size;v++){int s=0;for(int j=0;j<5;j++)s|=((v>>ab[j])&1)<<j;label[v]=s;}
                for(int i=0;i<paths.Length;i++){
                    Array.Clear(bins,0,size);
                    foreach(int v in paths[i])bins[v&~axes]|=1U<<label[v];
                    for(int f=0;f<size;f++)if((f&axes)==0 && desired.Contains(bins[f]))o.WriteLine(i+" "+axes+" "+f+" "+bins[f]);
                }
            }
        }
    }
}
