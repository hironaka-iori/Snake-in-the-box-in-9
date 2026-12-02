using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

partial class UnionPaths {
    static int Root(int[] parent,int i){while(i!=parent[i]){parent[i]=parent[parent[i]];i=parent[i];}return i;}
    static string Forest(sbyte[] s,int[] comp,int x,int y) {
        int[] parent=Enumerable.Range(0,514).ToArray();
        bool cyclic=false;
        for(int t=0;t<2;t++){
            int v=t==0?x:y,d=0;
            for(int a=0;a<9;a++){
                int w=nb[v,a];if(s[w]==2){
                    d++;int degW=0;for(int k=0;k<9;k++)if(s[nb[w,k]]==2||nb[w,k]==x||nb[w,k]==y)degW++;
                    if(degW>2)return "degree";
                    int u=Root(parent,v),z=Root(parent,comp[w]);if(u==z)cyclic=true;else parent[u]=z;
                }
                else if(w==(t==0?y:x))d++;
            }
            if(d>2)return "degree";
        }
        for(int b=0;b<9;b++)if(nb[x,b]==y && Root(parent,x)==Root(parent,y))cyclic=true;
        return cyclic?"cycle":"search";
    }
    public static void Main(string[] args){
        var rows=File.ReadAllLines(args[0]);cap=int.Parse(args[2]);report=192;best=191;limit=2;
        for(int x=0;x<512;x++)for(int b=0;b<9;b++)nb[x,b]=x^(1<<b);
        var A=Array.ConvertAll(rows[0].Split(','),int.Parse);var B=Array.ConvertAll(rows[1].Split(','),int.Parse);
        var s0=new sbyte[512];foreach(int x in A)s0[x]++;foreach(int x in B)s0[x]++;
        var comp=new int[512];int mark=-1;
        foreach(int v in A){if(s0[v]!=2){mark=-1;continue;}if(mark<0)mark=v;comp[v]=mark;}
        int[] ext=Array.ConvertAll(rows[2].Split(','),int.Parse);int first=int.Parse(args[3]),last=int.Parse(args[4]),rank=0;
        using(wr=new StreamWriter(args[1],true)){
          for(int j=0;j<ext.Length&&!stop;j++)for(int k=j+1;k<ext.Length&&!stop;k++){
            int x=ext[j],y=ext[k],t=rank++;if(t<first||t>=last)continue;
            string why=Forest(s0,comp,x,y);nodes=0;timed=false;
            if(why=="search"){
                var s=(sbyte[])s0.Clone();s[x]=s[y]=2;all=Enumerable.Range(0,512).Where(v=>s[v]>0).ToArray();
                ia=t;ib=x;iso=y;Search(s);
            }
            wr.WriteLine("CASE "+t+" "+x+" "+y+" "+why+" "+nodes+" "+(timed?1:0));wr.Flush();
          }
        }
    }
}
