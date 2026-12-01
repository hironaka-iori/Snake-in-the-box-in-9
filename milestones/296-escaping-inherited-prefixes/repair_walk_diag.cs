using System;
using System.Collections.Generic;
using System.IO;

class WalkDiagnostic
{
    struct Move { public int l,r,m; }
    static int[] weight=new int[512];
    static int n, lo, hi, threshold, firstBest, firstNeutral;
    static int nonReturnBest=1000;
    static long pairs,inverses,nonReturnCount,zeros,ones;
    static int[] zeroWitness;
    static int[,] prefixBad, fixedBad;
    static byte[][] footprint;

    static List<Move> Moves(int[] p)
    {
        List<Move> moves=new List<Move>();
        for(int side=0;side<2;side++)
        {
            int port=side==0?lo:hi;
            int dir=side==0?-1:1;
            int edges=side==0?lo:n-1-hi;
            for(int a=1;a<=edges;a++)
            {
                int s=port+dir*a;
                int first=p[s]^p[s-dir];
                for(int b=a+1;b<=edges;b++)
                {
                    int j=port+dir*b, mask=first^p[j]^p[j-dir];
                    if(mask!=0)moves.Add(new Move{l=Math.Min(s,j-dir),r=Math.Max(s,j-dir),m=mask});
                }
                int end=port+dir*edges;
                for(int d=0;d<9;d++) if(first!=(1<<d))
                    moves.Add(new Move{l=Math.Min(s,end),r=Math.Max(s,end),m=first^(1<<d)});
            }
        }
        return moves;
    }

    static void Apply(int[] p,Move e)
    {
        for(int i=e.l;i<=e.r;i++)p[i]^=e.m;
    }

    static int Tables(int[] p)
    {
        int sum=0;
        for(int i=0;i<n;i++)
        {
            int run=0,v=p[i];
            for(int j=0;j<n;j++)
            {
                if((j<i-1 || j>i+1) && weight[p[j]^v]<=1)run++;
                prefixBad[i,j+1]=run;
            }
            sum+=run;
            byte[] current=footprint[i+1];
            Buffer.BlockCopy(footprint[i],0,current,0,512);
            current[v]++;
            for(int d=0;d<9;d++)current[v^(1<<d)]++;
        }
        int defects=sum/2;
        for(int l=0;l<n;l++)
        {
            int cut=0;
            for(int r=l;r<n;r++)
            {
                cut+=prefixBad[r,n]-2*(prefixBad[r,r]-prefixBad[r,l]);
                fixedBad[l,r]=defects-cut;
            }
        }
        return defects;
    }

    static void Second(int[] p,Move a,Move b)
    {
        pairs++;
        if(a.l==b.l && a.r==b.r && a.m==b.m)
        {
            inverses++;
            if(threshold==0)zeros++;
            if(threshold==1)ones++;
            return;
        }
        int fixedCount=fixedBad[b.l,b.r],limit=Math.Max(threshold,nonReturnBest);
        if(fixedCount>limit)return;
        // Old nonconsecutive defective pairs on one side of the cut all remain.
        // The new cross-cut contacts include each prescribed boundary edge once.
        int defect=fixedCount-(b.l>0?1:0)-(b.r<n-1?1:0);
        byte[] total=footprint[n],before=footprint[b.l],through=footprint[b.r+1];
        for(int i=b.l;i<=b.r;i++)
        {
            int v=p[i]^b.m;
            defect+=total[v]-through[v]+before[v];
            if(defect>limit)return;
        }
        if(defect==0)
        {
            zeros++;
            if(zeroWitness==null){zeroWitness=(int[])p.Clone();Apply(zeroWitness,b);}
        }
        if(defect==1)ones++;
        if(defect<nonReturnBest){nonReturnBest=defect;nonReturnCount=0;}
        if(defect==nonReturnBest)nonReturnCount++;
    }

    static int[] Extend(int[] donor,int target,Random random)
    {
        List<int> p=new List<int>(donor);
        while(p.Count<target+1)
        {
            int best=int.MaxValue;
            List<int> ties=new List<int>();
            for(int side=0;side<2;side++) for(int d=0;d<9;d++)
            {
                int index=side==0?0:p.Count-1;
                int v=p[index]^(1<<d),score=0;
                for(int k=0;k<p.Count;k++)if(k!=index && weight[v^p[k]]<=1)score++;
                if(score<best){ties.Clear();best=score;}
                if(score==best)ties.Add(side*9+d);
            }
            int edge=ties[random.Next(ties.Count)];
            if(edge<9){p.Insert(0,p[0]^(1<<edge));lo++;hi++;}
            else p.Add(p[p.Count-1]^(1<<(edge-9)));
        }
        return p.ToArray();
    }

    static void Main(string[] args)
    {
        int[] donor=Array.ConvertAll(File.ReadAllText(args[0]).Trim().Split(' '),int.Parse);
        lo=int.Parse(args[2]);hi=int.Parse(args[3]);
        for(int i=1;i<512;i++)weight[i]=weight[i>>1]+(i&1);
        int[] p=Extend(donor,int.Parse(args[4]),new Random(int.Parse(args[5])));
        n=p.Length;prefixBad=new int[n,n+1];fixedBad=new int[n,n];
        footprint=new byte[n+1][];for(int i=0;i<=n;i++)footprint[i]=new byte[512];
        threshold=Tables(p);
        if(threshold!=1)throw new InvalidDataException("Expected exactly one starting defect");
        List<Move> first=Moves(p);
        firstBest=int.MaxValue;
        foreach(Move a in first)
        {
            Apply(p,a);
            int defect=Tables(p);
            firstBest=Math.Min(firstBest,defect);
            if(defect==threshold)firstNeutral++;
            foreach(Move b in Moves(p))Second(p,a,b);
            Apply(p,a);
        }
        using(StreamWriter f=new StreamWriter(args[1]))
        {
            f.WriteLine(string.Join(" ",Array.ConvertAll(p,x=>x.ToString())));
            f.WriteLine(first.Count+" "+firstBest+" "+firstNeutral+" "+pairs+" "+inverses+
                " "+zeros+" "+ones+" "+nonReturnBest+" "+nonReturnCount);
            if(zeroWitness!=null)f.WriteLine(string.Join(" ",Array.ConvertAll(zeroWitness,x=>x.ToString())));
        }
    }
}
