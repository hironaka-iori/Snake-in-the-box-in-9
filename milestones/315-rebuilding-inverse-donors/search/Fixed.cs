using System.Linq;
using System;
using System.IO;

// Use the chart and traversal from Round 314 on an independently recovered placement.
partial class Three {
    static int[][] guide=new int[3][];
    static int[] sequence=new int[3];
    static int NextAxis(int side,int u,int depth,int b){
        var g=guide[side];
        if(depth+1>=g.Length||u!=g[depth])return b;
        int delta=u^g[depth+1],preferred=0;
        while((1<<preferred)!=delta)preferred++;
        return b==0?preferred:(b<=preferred?b-1:b);
    }
    public static void Fixed(string[] args) {
        n=int.Parse(args[2]);target=int.Parse(args[3]);cap=int.Parse(args[4]);size=1<<n;
        retained=new bool[size];contacts=new int[size];blocked=new int[size];
        seen=new int[size];queue=new int[size];inside=new[]{new int[size],new int[size],new int[size]};
        using(output=new StreamWriter(args[1]))
        foreach(string line in File.ReadLines(args[0])) {
            string[] items=line.Split(' ');
            id=int.Parse(items[0]);lo=int.Parse(items[1]);hi=int.Parse(items[2]);shift=int.Parse(items[3]);gap=int.Parse(items[4]);
            donor=Array.ConvertAll(items[5].Split(','),int.Parse);
            for(int j=0;j<3;j++)guide[j]=Array.ConvertAll(items[6+j].Split(','),int.Parse);
            sequence=Enumerable.Range(0,3).OrderBy(i=>guide[i].Length).ToArray();
            clean=reachable=nodes=solutions=capped=0;best=-1;
            Chart();
            output.WriteLine("S "+id+" "+reachable+" "+nodes+" "+solutions+" "+capped+" "+best);output.Flush();
            if(halt)break;
        }
    }
}
class FixedRoot {public static void Main(string[] args){Three.Fixed(args);}}
