using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.IO;

class RepairWalk
{
    static readonly int[] Weight = new int[512];
    static readonly ulong[,] Keys = new ulong[256,512];
    static int[] path, leftPort, rightPort;
    static int[] donor;
    static int lo, hi, n, score, initial, best, epoch, iterations, exhaustiveMinimum, exhaustiveNeutral;
    static long proposals, exhaustiveCount;
    static ulong hash;
    static byte[][] prefix;
    static Random rng;
    static List<int[]> elite = new List<int[]>();
    static HashSet<ulong> tabu = new HashSet<ulong>();
    static Queue<ulong> queue = new Queue<ulong>();
    static int[] witness;
    struct Move { public int lo, hi, shift, score; public ulong hash; }
    static Move next;
    static double priority, temperature;

    static int Defects(int[] p)
    {
        int d=0;
        for(int i=0;i<p.Length;i++)
        {
            if(i>0 && Weight[p[i]^p[i-1]]!=1) throw new InvalidDataException("Broken walk");
            for(int j=0;j<i-1;j++) if(Weight[p[i]^p[j]]<=1) d++;
        }
        return d;
    }

    static void Prepare()
    {
        hash=0;
        for(int i=0;i<n;i++)
        {
            int v=path[i];
            byte[] row=prefix[i+1];
            Buffer.BlockCopy(prefix[i],0,row,0,512);
            row[v]++;
            for(int d=0;d<9;d++) row[v^(1<<d)]++;
            hash ^= Keys[i,v];
        }
    }

    // The translated interval retains all its internal distances. Only contacts
    // with outside positions change; consecutive pairs remain cube edges.
    static void Consider(int a,int b,int shift,bool full)
    {
        if(shift==0) return;
        byte[] before=prefix[a], through=prefix[b+1], total=prefix[n];
        int d=score;
        ulong key=hash;
        for(int i=a;i<=b;i++)
        {
            int v=path[i],w=v^shift;
            d+=total[w]-through[w]+before[w]-total[v]+through[v]-before[v];
            key^=Keys[i,v]^Keys[i,w];
        }
        proposals++;
        if(full && iterations==0)
        {
            exhaustiveCount++;
            if(d<exhaustiveMinimum) exhaustiveMinimum=d;
            if(d==initial) exhaustiveNeutral++;
        }
        if(tabu.Contains(key) && d>0) return;
        double rank=d==0 ? -1e100 : d+temperature*Math.Log(-Math.Log((rng.NextDouble()+1e-12)/(1.0+2e-12)));
        if(rank<priority)
        {
            priority=rank;
            next=new Move {lo=a,hi=b,shift=shift,score=d,hash=key};
        }
    }

    static void Offer(int[] arm,int i,int j,int newAxis,bool full)
    {
        int a=arm[i],b=arm[j-1];
        int change=path[arm[i]]^path[arm[i-1]];
        change^=newAxis!=0 ? newAxis : path[arm[j]]^path[arm[j-1]];
        Consider(Math.Min(a,b),Math.Max(a,b),change,full);
    }

    static void All(int[] arm)
    {
        int m=arm.Length-1;
        for(int i=1;i<=m;i++)
        {
            for(int j=i+1;j<=m;j++) Offer(arm,i,j,0,true);
            for(int d=0;d<9;d++) Offer(arm,i,m+1,1<<d,true);
        }
    }

    static void Sample(int[] problem,int count)
    {
        for(int k=0;k<count;k++)
        {
            int[] arm;
            int centre;
            if(problem.Length>0 && rng.Next(4)!=0)
            {
                int p=problem[rng.Next(problem.Length)];
                arm=p<lo ? leftPort : rightPort;
                centre=p<lo ? lo-p : p-hi;
            }
            else
            {
                arm=rng.Next(2)==0 ? leftPort : rightPort;
                if(arm.Length<2) continue;
                centre=rng.Next(1,arm.Length);
            }
            int m=arm.Length-1;
            int reach=rng.Next(3)==0 ? m : rng.Next(2,15);
            int i=rng.Next(Math.Max(1,centre-reach+1),centre+1);
            if(centre==m || rng.Next(6)==0) Offer(arm,i,m+1,1<<rng.Next(9),false);
            else Offer(arm,i,rng.Next(centre+1,Math.Min(m,centre+reach)+1),0,false);
        }
    }

    static void Save()
    {
        if(score<best)
        {
            if(Defects(path)!=score) throw new InvalidDataException("Defect update");
            best=score; elite.Clear();
        }
        if(score==best)
        {
            bool duplicate=false;
            foreach(int[] prior in elite)
            {
                bool match=true;
                for(int i=0;i<n && match;i++) match=prior[i]==path[i];
                if(match) {duplicate=true;break;}
            }
            if(!duplicate)
            {
                if(elite.Count==24) elite.RemoveAt(rng.Next(1,24));
                elite.Add((int[])path.Clone());
            }
        }
        if(score==0)
        {
            if(Defects(path)!=0) throw new InvalidDataException("Invalid candidate");
            for(int i=0;i<donor.Length;i++) if(path[lo+i]!=donor[i])
                throw new InvalidDataException("Middle changed");
            witness=(int[])path.Clone();
        }
    }

    static void Restart()
    {
        path=(int[])elite[rng.Next(elite.Count)].Clone();
        score=best; epoch=0; tabu.Clear();queue.Clear();Prepare();
    }

    // Extend a fixed-length control at either tip, choosing the least available
    // additional defects. Random choices distinguish ties at different seeds.
    static void Extend(int target)
    {
        while(path.Length<target+1)
        {
            int low=int.MaxValue; List<int> choices=new List<int>();
            for(int side=0;side<2;side++) for(int d=0;d<9;d++)
            {
                int index=side==0 ? 0 : path.Length-1;
                int v=path[index]^(1<<d),bad=0;
                for(int j=0;j<path.Length;j++) if(j!=index && Weight[v^path[j]]<=1) bad++;
                if(bad<low) {low=bad;choices.Clear();}
                if(bad==low) choices.Add(9*side+d);
            }
            int opt=choices[rng.Next(choices.Count)];
            List<int> p=new List<int>(path);
            if(opt<9) {p.Insert(0,path[0]^(1<<opt));lo++;hi++;}
            else p.Add(path[path.Length-1]^(1<<(opt-9)));
            path=p.ToArray();
        }
    }

    static void Main(string[] args)
    {
        string[] words=File.ReadAllText(args[0]).Split(new[]{' ','\r','\n'},StringSplitOptions.RemoveEmptyEntries);
        path=Array.ConvertAll(words,int.Parse);
        lo=int.Parse(args[2]);hi=int.Parse(args[3]);
        int target=int.Parse(args[4]),seconds=int.Parse(args[5]),limit=int.Parse(args[6]);
        int seed=int.Parse(args[7]),samples=int.Parse(args[8]); rng=new Random(seed);
        for(int i=1;i<512;i++) Weight[i]=Weight[i>>1]+(i&1);
        ulong r=88172645463325252UL;
        for(int i=0;i<256;i++) for(int v=0;v<512;v++)
        { r^=r<<13; r^=r>>7; r^=r<<17; Keys[i,v]=r; }
        donor=new int[hi-lo+1]; Array.Copy(path,lo,donor,0,donor.Length);
        Extend(target); n=path.Length;
        leftPort=new int[lo+1]; for(int i=0;i<=lo;i++) leftPort[i]=lo-i;
        rightPort=new int[n-hi]; for(int i=0;i<rightPort.Length;i++) rightPort[i]=hi+i;
        prefix=new byte[n+1][];for(int i=0;i<=n;i++) prefix[i]=new byte[512];
        score=initial=Defects(path);best=int.MaxValue;exhaustiveMinimum=int.MaxValue;
        Prepare();Save();
        Stopwatch timer=Stopwatch.StartNew();
        while(witness==null && iterations<limit && (seconds==0 || timer.Elapsed.TotalSeconds<seconds))
        {
            List<int> problem=new List<int>();
            for(int i=0;i<n;i++) if((i<lo || i>hi) &&
                prefix[n][path[i]]-1>((i==0 || i==n-1)?1:2)) problem.Add(i);
            if(epoch>=120) Restart();
            priority=double.PositiveInfinity;
            temperature=epoch%30<22 ? .32 : .95;
            if(iterations==0 || (epoch%30==0 && score<=best+2))
            {All(leftPort);All(rightPort);}
            else Sample(problem.ToArray(),samples);
            if(double.IsPositiveInfinity(priority)) {Restart();iterations++;continue;}
            for(int i=next.lo;i<=next.hi;i++) path[i]^=next.shift;
            score=next.score;
            if(tabu.Add(next.hash)) queue.Enqueue(next.hash);
            if(queue.Count>70) tabu.Remove(queue.Dequeue());
            iterations++;epoch++;Prepare();Save();
        }
        using(StreamWriter f=new StreamWriter(args[1]))
        {
            f.WriteLine(initial+" "+best+" "+iterations+" "+proposals+" "+timer.ElapsedMilliseconds);
            f.WriteLine(exhaustiveCount+" "+(exhaustiveCount==0 ? -1 : exhaustiveMinimum)+" "+exhaustiveNeutral);
            if(witness!=null) f.WriteLine(string.Join(" ",Array.ConvertAll(witness,x=>x.ToString(CultureInfo.InvariantCulture))));
        }
    }
}
