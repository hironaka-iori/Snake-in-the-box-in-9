using System;
using System.IO;
using System.Linq;
class Gaps {
    static int[] stamp=new int[512],degrees=new int[512],seen=new int[512],vertices=new int[208];static int epoch;
    static bool[] face=new bool[512];static int[] F,q;
    static int Geometry(int lo,int hi,int gapLo,int gapHi,out int count){
        epoch++;count=0;foreach(int v in F){vertices[count++]=v;stamp[v]=epoch;}
        for(int i=lo;i<=hi;i++){
            if(i>=gapLo && i<=gapHi)continue;
            int v=q[i];if(stamp[v]==epoch)continue;
            if(v<32 && !face[v])return 0;
            vertices[count++]=v;stamp[v]=epoch;
        }
        for(int i=0;i<count;i++){
            int v=vertices[i],degree=0;
            for(int a=0;a<9;a++)if(stamp[v^(1<<a)]==epoch && ++degree>2)return 0;
            degrees[v]=degree;
        }
        int covered=0,parts=0;
        for(int i=0;i<count;i++){
            int v=vertices[i];if(degrees[v]>1 || seen[v]==epoch)continue;
            int prev=-1;parts++;
            while(v>=0){seen[v]=epoch;covered++;int next=-1;
                for(int a=0;a<9;a++){int u=v^(1<<a);if(u!=prev && stamp[u]==epoch){next=u;break;}}
                prev=v;v=next;
            }
        }
        return covered==count?parts:0;
    }
    static void Main(string[] args){
        F=Array.ConvertAll(File.ReadAllText(args[1]).Split(','),int.Parse);foreach(int v in F)face[v]=true;
        int low=int.Parse(args[2]),high=int.Parse(args[3]),endtrim=int.Parse(args[4]),minArm=int.Parse(args[5]);
        using(var o=new StreamWriter(args[6])){
            int id=0;long tried=0,kept=0;
            foreach(string row in File.ReadAllLines(args[0])){
                q=Array.ConvertAll(row.Split(','),int.Parse);
                for(int lo=0;lo<=endtrim;lo++)for(int hi=q.Length-1-endtrim;hi<q.Length;hi++)
                    for(int width=low;width<=high;width++)
                        for(int l=lo+minArm+1;l+width+minArm<=hi;l++){
                            int r=l+width-1,c;tried++;int k=Geometry(lo,hi,l,r,out c);
                            if(k>0){o.WriteLine(id+" "+lo+" "+hi+" "+l+" "+r+" "+k+" "+c);kept++;}
                        }
                id++;
            }
            Console.WriteLine(tried+" gap placements, "+kept+" valid forests");
        }
    }
}
