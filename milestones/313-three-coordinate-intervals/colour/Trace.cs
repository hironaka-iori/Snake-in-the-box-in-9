using System;
using System.IO;
using System.Linq;

partial class Colour {
    public static void Initialise(int d,int budget,StreamWriter writer) {
        n=d;baseDim=d-3;size=1<<baseDim;limit=budget;output=writer;mode="find";
        for(int i=1;i<pop.Length;i++)pop[i]=pop[i>>1]+(i&1);
    }
    public static bool Complete(int[] path,int id,int first,int last,int liftedBit) {
        count=path.Length;source=id;at=first;other=last;axis=liftedBit;
        for(axes=0;axes<(1<<n);axes++)if(pop[axes]==3){
            for(int i=0;i<count;i++) {
                int compact=0,k=0;
                for(int j=0;j<n;j++)if((axes&(1<<j))==0)compact|=((path[i]>>j)&1)<<k++;
                baseSite[i]=compact;
            }
            Solve();if(stop)return true;
        }
        return false;
    }
    public static string Total(){return tries+" "+loops+" "+failed+" "+unknown+" "+success+" "+nodes;}
}
partial class Lifts {
    public static void TraceMain(string[] args) {
        dim=int.Parse(args[1]);threshold=int.Parse(args[4]);minimum=threshold;excludeStars=threshold>=0;
        for(int i=1;i<weights.Length;i++)weights[i]=weights[i>>1]+(i&1);
        using(var output=new StreamWriter(args[2]))using(var stats=new StreamWriter(args[3])){
            Colour.Initialise(dim,int.Parse(args[5]),output);
            foreach(string line in File.ReadLines(args[0])) {
                q=Array.ConvertAll(line.Split(','),int.Parse);n=q.Length;stride=n+1;
                for(int t=0;t<5;t++)ps[t]=new int[stride*stride];
                for(int v=0;v<index.Length;v++)index[v]=-1;
                for(int j=0;j<n;j++)index[q[j]]=j;
                int walks=0;
                for(int a=0;a<dim && !done;a++){
                    bit=1<<a;Tables();
                    for(lo=0;lo<n && !done;lo++)for(hi=lo;hi<n && !done;hi++)if(Wanted()){
                        walks++;done=Colour.Complete(Make(),qid,lo,hi,bit);
                    }
                }
                stats.WriteLine(qid+" "+walks+" "+Colour.Total());stats.Flush();
                if(done)break;qid++;
            }
        }
    }
}
class TraceRoot {public static void Main(string[] args){Lifts.TraceMain(args);}}
