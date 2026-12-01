using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

// All candidate translations preserve the two bonds where an interval meets its complement.
class Repair {
    static int[] bits=new int[512];static Random rng=new Random(298);
    static long moves,low,rotations,parents,unchanged;
    static int limit,fan,slack;static int[] found;static HashSet<string> seen=new HashSet<string>();
    static string Word(int[] q,bool reverse) {
        var chars=new char[q.Length-1];var labels=new char[512];char next='0';
        for(int i=0;i<chars.Length;i++){
            int j=reverse?chars.Length-1-i:i,k=q[j]^q[j+1];
            if(labels[k]==0)labels[k]=next++;
            chars[i]=labels[k];
        }
        return new string(chars);
    }
    static string Key(int[] q){var a=Word(q,false);var b=Word(q,true);return string.CompareOrdinal(a,b)<0?a:b;}
    static int Score(int[] q) {
        int score=0;
        for(int i=0;i<q.Length;i++)for(int j=0;j<i-1;j++)if(bits[q[i]^q[j]]<=1)score++;
        return score;
    }
    static List<int[]> Neighbours(int[] p,int budget,bool collect) {
        int n=p.Length;
        var cand=new List<int[]>();int pool=0;
        var pos=new int[512];for(int i=0;i<512;i++)pos[i]=-1;
        for(int i=0;i<n;i++){if(pos[p[i]]>=0)throw new Exception("walk repeats");pos[p[i]]=i;}
        var chords=new List<int[]>();
        for(int i=0;i<n;i++)for(int b=0;b<9;b++){
            int j=pos[p[i]^(1<<b)];if(j>i+1)chords.Add(new int[]{i,j});
        }
        if(chords.Count==0){found=p;return cand;}
        if(collect)foreach(var c in chords) {
            int[] q=(int[])p.Clone();
            if(c[0]==0)Array.Reverse(q,0,c[1]);
            else if(c[1]==n-1)Array.Reverse(q,c[0]+1,n-c[0]-1);
            else continue;
            rotations++;if(seen.Add(Key(q)))cand.Add(q);
        }
        for(int l=0;l<n;l++)for(int r=l;r<n;r++){
            if(l==0 && r==n-1)continue;
            int preserved=0;
            foreach(var c in chords)if((l<=c[0] && c[0]<=r)==(l<=c[1] && c[1]<=r))preserved++;
            if(preserved>budget)continue;
            int a=l==0?0:p[l]^p[l-1],b=r==n-1?0:p[r]^p[r+1];
            int first=a==0?b:a;
            for(int j=0;j<9;j++){
                int h=first^(1<<j);
                if(h==0 || (a!=0 && bits[a^h]!=1) || (b!=0 && bits[b^h]!=1))continue;
                moves++;int score=preserved;
                bool inside=r-l+1<=n-(r-l+1),bad=false;
                int start=inside?l:0,end=inside?r:n-1;
                for(int i=start;i<=end && score<=budget && !bad;i++){
                    if(!inside && i==l){i=r;continue;}
                    int v=p[i]^h,o=pos[v];
                    if(o>=0 && ((l<=o && o<=r)!=inside)){bad=true;break;}
                    for(int k=0;k<9;k++){
                        int t=pos[v^(1<<k)];
                        if(t>=0 && ((l<=t && t<=r)!=inside) && Math.Abs(i-t)>1)score++;
                    }
                }
                if(bad || score>budget)continue;
                low++;if(score==0){
                    found=(int[])p.Clone();for(int k=l;k<=r;k++)found[k]^=h;
                    if(Score(found)!=0)throw new Exception("Invalid repair");
                    return cand;
                }
                if(!collect)continue;
                // Store a bounded range of surviving walks per parent before exact comparison.
                pool++;int slot=pool<=fan?cand.Count:rng.Next(pool);
                if(slot>=fan && pool>fan)continue;
                var q=(int[])p.Clone();for(int k=l;k<=r;k++)q[k]^=h;
                if(Score(q)!=score)throw new Exception("Score mismatch");
                if(!seen.Add(Key(q))){unchanged++;continue;}
                if(slot<cand.Count)cand[slot]=q;else cand.Add(q);
            }
        }
        return cand;
    }
    static void Main(string[] args) {
        limit=int.Parse(args[1]);fan=int.Parse(args[2]);slack=int.Parse(args[3]);
        for(int v=1;v<512;v++)bits[v]=1+bits[v&(v-1)];
        var pending=new Queue<int[]>();int seeds=0;
        foreach(string s in File.ReadLines(args[0])){
            var q=Array.ConvertAll(s.Split(' '),int.Parse);
            if(seen.Add(Key(q))){pending.Enqueue(q);seeds++;}
        }
        while(pending.Count>0 && parents<limit && found==null){
            var p=pending.Dequeue();parents++;
            bool collect=seen.Count<limit*4+seeds;
            var next=Neighbours(p,collect?Math.Min(3,Score(p)+slack):0,collect);
            if(collect)foreach(var q in next)pending.Enqueue(q);
        }
        Console.WriteLine("stats "+seeds+" "+parents+" "+moves+" "+low+" "+rotations+" "+unchanged+" "+seen.Count+" "+pending.Count);
        if(found!=null)Console.WriteLine("PATH "+string.Join(",",found));
    }
}
