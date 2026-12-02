using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
class Unjoin {
    class Segment {public int a,b;}
    static int weight(int x){int n=0;while(x>0){x&=x-1;n++;}return n;}
    static void Main(string[] args){
        int dim=int.Parse(args[2]),gain=int.Parse(args[3]),length=int.Parse(args[4]),space=1<<dim;
        var donors=File.ReadAllLines(args[0]);long pairs=0,wins=0,strict=0;
        using(var w=new StreamWriter(args[1]))for(int id=0;id<donors.Length;id++){
            int[] q=Array.ConvertAll(donors[id].Split(','),int.Parse),at=Enumerable.Repeat(-1,space).ToArray();for(int i=0;i<q.Length;i++)at[q[i]]=i;
            int[] lo=new int[q.Length],hi=new int[q.Length];
            for(int mask=1;mask<space;mask++){
                int k=weight(mask);if(k<2||2*k+2>gain)continue;
                var segments=new List<Segment>();
                for(int i=0;i<q.Length;i++){
                    int x=q[i]^mask,j=at[x];
                    if(j>i&&j-i+k<=gain)segments.Add(new Segment{a=i,b=j});
                    int low=j<0?q.Length:j,high=j;for(int b=0;b<dim;b++){j=at[x^(1<<b)];if(j>=0){low=Math.Min(low,j);high=Math.Max(high,j);}}
                    lo[i]=low;hi[i]=high;
                }
                foreach(var l in segments)foreach(var r in segments){
                    if(l.b+2>r.a||r.b-r.a+l.b-l.a>gain||(r.b-r.a==k&&l.b-l.a==k))continue;
                    if(l.a<length||q.Length-1-r.b<length)continue;pairs++;
                    bool ok=true;for(int v=l.b+1;v<r.a;v++)if(lo[v]<l.a||hi[v]>r.b){ok=false;break;}
                    if(!ok)continue;wins++;if(r.b-r.a>k&&l.b-l.a>k)strict++;
                    w.WriteLine(id+" "+mask+" "+l.a+" "+l.b+" "+r.a+" "+r.b);
                }
            }
        }
        Console.WriteLine(pairs+" "+wins+" "+strict);
    }
}
