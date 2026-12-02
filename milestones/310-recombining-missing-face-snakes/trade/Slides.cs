using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

class Slides {
    static int[][] bank;
    static int[] path, owner=new int[512], neighbours=new int[512], moved=new int[256], targets=new int[256];
    static bool[] marked=new bool[512];
    static List<int> bad=new List<int>();
    static Random random;
    static bool restrictFace;
    static int penalty, best=999;
    static long proposals, accepted, edits, repairs;

    static void Mark(int x,int index) {
        owner[x]=index;
        for(int b=1;b<512;b<<=1) neighbours[x^b]+=index<0?-1:1;
    }
    static void Chords() {
        bad.Clear();
        for(int i=0;i<path.Length;i++)
            for(int b=1;b<512;b<<=1) {
                int j=owner[path[i]^b];
                if(j>i+1) {bad.Add(i);bad.Add(j);}
            }
        penalty=bad.Count/2;
    }
    static void Initialise(int[] seed) {
        path=(int[])seed.Clone();Array.Clear(neighbours,0,512);
        for(int i=0;i<512;i++) owner[i]=-1;
        for(int i=0;i<path.Length;i++) Mark(path[i],i);
        Chords();best=Math.Min(best,penalty);
    }
    static void Attempt(int ceiling,double uphill) {
        int n=path.Length, idx=random.Next(n),width=1+random.Next(1+random.Next(24));
        if(random.Next(100)<60 && bad.Count>0)idx=bad[random.Next(bad.Count)];
        int s=Math.Max(0,idx-random.Next(width)), t=Math.Min(n-1,s+width-1);
        int b1=1<<random.Next(9),b2=1<<random.Next(9);
        if(b1==b2)return;
        int pair=b1|b2,anchor=s>0?path[s-1]:path[t+1];
        if(s>0 && t+1<n) {
            int d=(anchor^path[t+1])&pair;
            if(d==b1||d==b2)return;
        }
        int k=0;
        for(int j=s;j<=t;j++) {
            int x=path[j], d=(x^anchor)&pair;
            if(d==0||d==pair)continue;
            int y=x^pair;
            if(marked[x]||(restrictFace && y<32)||(owner[y]>=0&&(owner[y]<s||owner[y]>t)))return;
            moved[k]=j;targets[k++]=y;
        }
        if(k==0)return;
        for(int h=0;h<k;h++)Mark(path[moved[h]],-1);
        int delta=0;
        for(int h=0;h<k;h++)delta+=neighbours[targets[h]]-neighbours[path[moved[h]]];
        if(penalty+delta>ceiling || (delta>0 && random.NextDouble()>uphill)) {
            for(int h=0;h<k;h++)Mark(path[moved[h]],moved[h]);
            return;
        }
        for(int h=0;h<k;h++){path[moved[h]]=targets[h];Mark(targets[h],moved[h]);}
        accepted++;edits+=k;
        // Chords between the moved set and its complement can move to other indices even at equal energy.
        Chords();
        if(penalty<best)best=penalty;
    }

    public static void Main(string[] args) {
        bank=File.ReadAllLines(args[0]).Select(l=>Array.ConvertAll(l.Split(','),int.Parse)).ToArray();
        restrictFace=args[1]!="-";
        if(restrictFace) foreach(string s in args[1].Split(',')) marked[int.Parse(s)]=true;
        int rounds=int.Parse(args[3]), attempts=int.Parse(args[4]);random=new Random(int.Parse(args[5]));
        using(var w=new StreamWriter(args[2])) {
            for(int k=0;k<rounds;k++) {
                int id=k%bank.Length;Initialise(bank[id]);
                int ceiling=2+(k/bank.Length)%4;double uphill=0.04+0.015*ceiling;
                for(int j=0;j<attempts && penalty>0;j++){proposals++;Attempt(ceiling,uphill);}
                if(penalty==0) {repairs++;w.WriteLine(id+" "+string.Join(",",path));w.Flush();if(repairs>=25)break;}
            }
            w.WriteLine("TOTAL "+proposals+" "+accepted+" "+edits+" "+repairs+" "+best);
        }
    }
}

