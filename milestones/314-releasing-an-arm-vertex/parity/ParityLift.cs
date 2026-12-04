using System;
using System.IO;
using System.Linq;

// Decide every unrestricted redrawing of the unanchored chronological parity.
class ParityLift {
    int n, size, count;
    int[] walk, frequency, adjacent;
    int repeated;
    long charts, possible;
    StreamWriter paths;

    ParityLift(int dimension, StreamWriter output) {
        n=dimension; size=1<<n; paths=output;
        frequency=new int[size]; adjacent=new int[size];
    }

    void Anchor(int vertex, int delta) {
        if (delta>0 && frequency[vertex]==1) repeated++;
        if (delta<0 && frequency[vertex]==2) repeated--;
        frequency[vertex]+=delta;
        for(int bit=1;bit<size;bit<<=1) adjacent[vertex^bit]+=delta;
    }

    int Choice(int t) {
        if(t==0 || t==count-1) {
            int a=walk[t==0?1:t-1];
            for(int bit=1;bit<size;bit<<=1) if(adjacent[a^bit]==1) return a^bit;
            return -1;
        }
        int x=walk[t-1], diff=x^walk[t+1];
        int first=diff & -diff, second=diff^first;
        if(first==0 || second==0 || (second&(second-1))!=0) return -1;
        if(adjacent[x^first]==2) return x^first;
        return adjacent[x^second]==2?x^second:-1;
    }

    bool Check(int phase) {
        if(repeated!=0) return false;
        for(int t=1-phase;t<count;t+=2) if(Choice(t)<0) return false;
        return true;
    }

    void Survey(int[] donor,int id,bool stopOnWitness) {
        charts=possible=0;count=donor.Length+2;
        walk=new int[count];
        for(int bit=1;bit<size;bit<<=1)for(int left=0;left<donor.Length;left++)for(int phase=0;phase<2;phase++) {
            Array.Clear(frequency,0,size);Array.Clear(adjacent,0,size);repeated=0;
            for(int t=0;t<count;t++) {
                walk[t]=t<=left?donor[t]:t==left+1?donor[left]^bit:donor[t-2];
                if((t&1)==phase) Anchor(walk[t],1);
            }
            for(int right=left;right<donor.Length;right++) {
                charts++;
                if(Check(phase)) {
                    if(possible++==0) {
                        int[] q=(int[])walk.Clone();
                        for(int t=1-phase;t<count;t+=2) q[t]=Choice(t);
                        paths.WriteLine(id+" "+bit+" "+left+" "+right+" "+phase+" "+String.Join(",",q));
                        paths.Flush();
                    }
                    if(stopOnWitness) return;
                }
                if(right+1<donor.Length) {
                    int t=right+2;
                    if((t&1)==phase) Anchor(walk[t],-1);
                    walk[t]=donor[right+1]^bit;
                    if((t&1)==phase) Anchor(walk[t],1);
                }
            }
        }
    }

    static void Main(string[] args) {
        int n=int.Parse(args[0]);bool stop=args[4]=="1";
        using(var writer=new StreamWriter(args[2]))using(var rows=new StreamWriter(args[3])) {
            var search=new ParityLift(n,writer);int id=0;
            foreach(string line in File.ReadLines(args[1])) {
                var donor=Array.ConvertAll(line.Split(','),int.Parse);
                search.Survey(donor,id,stop);
                rows.WriteLine(id+" "+search.charts+" "+search.possible);rows.Flush();
                if(stop && search.possible>0)break;
                id++;
            }
        }
    }
}
