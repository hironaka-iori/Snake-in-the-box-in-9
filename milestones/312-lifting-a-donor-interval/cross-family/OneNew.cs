using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

partial class UnionPaths {
    public static void Main(string[] args) {
        var rows=File.ReadAllLines(args[0]);report=192;best=191;limit=5;
        cap=int.Parse(args[2]);int upper=int.Parse(args[3]),start=int.Parse(args[4]),end=int.Parse(args[5]);
        for(int v=0;v<512;v++)for(int k=0;k<9;k++)nb[v,k]=v^(1<<k);
        int chart=0;
        using(wr=new StreamWriter(args[1])){
            for(int i=0;i<rows.Length/2&&!stop;i++){
                var A=Array.ConvertAll(rows[2*i].Split(','),int.Parse);
                var B=Array.ConvertAll(rows[2*i+1].Split(','),int.Parse);
                var baseState=new sbyte[512];foreach(int v in A)baseState[v]++;foreach(int v in B)baseState[v]++;
                var ext=new List<int>();var inside=new int[512];
                for(int x=0;x<512;x++)for(int k=0;k<9;k++)if(baseState[nb[x,k]]==2)inside[x]++;
                for(int x=0;x<512;x++)if(baseState[x]==0 && inside[x]<=2){
                    bool allowed=true;for(int k=0;k<9;k++)if(baseState[nb[x,k]]==2 && inside[nb[x,k]]>=2)allowed=false;
                    if(allowed)ext.Add(x);
                }
                for(int j=0;j<ext.Count&&!stop;j++){
                    int x=ext[j];if(inside[x]>upper)continue;
                    chart++;if(chart-1<start || chart-1>=end)continue;
                    var s=(sbyte[])baseState.Clone();s[x]=2;all=Enumerable.Range(0,512).Where(v=>s[v]>0).ToArray();
                    ia=i;ib=x;iso=0;nodes=0;timed=false;Search(s);states+=nodes;if(timed)caps++;
                    wr.WriteLine("CASE "+i+" "+x+" "+inside[x]+" "+nodes+" "+(timed?1:0));wr.Flush();
                }
            }
            wr.WriteLine("TOTAL "+chart+" "+states+" "+caps+" "+solutions);
        }
    }
}
