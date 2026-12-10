using System;
using System.IO;
using System.Linq;
using System.Diagnostics;
using System.Collections.Generic;

// The two moving ends lie in the opposite 8-cube. The middle is held fixed.
class TwoEnds {
    struct Bits {
        public ulong A, B, C, D;
        public bool Has(int v) {
            return (((v<64 ? A : v<128 ? B : v<192 ? C : D) >> (v & 63)) & 1UL)!=0;
        }
        public void Put(int v) {
            ulong b=1UL<<(v&63);
            if(v<64) A|=b; else if(v<128) B|=b; else if(v<192) C|=b; else D|=b;
        }
        public void Merge(Bits s) { A|=s.A; B|=s.B; C|=s.C; D|=s.D; }
        public int Count() {return Pop(A)+Pop(B)+Pop(C)+Pop(D);}
        static int Pop(ulong x) {
            x-= (x>>1)&0x5555555555555555UL;
            x=(x&0x3333333333333333UL)+((x>>2)&0x3333333333333333UL);
            return (int)((((x+(x>>4))&0x0f0f0f0f0f0f0f0fUL)*0x0101010101010101UL)>>56);
        }
        public ulong Hash(int l,int r) {
            unchecked {
                ulong q = A*0x9e3779b97f4a7c15UL+B*0xbf58476d1ce4e5b9UL+
                    C*0x94d049bb133111ebUL+D*0x369dea0f31a53f85UL;
                q ^= ((ulong)(l+1)*1009UL+(ulong)(r+1))*0x27d4eb2f165667c5UL;
                return q^(q>>29);
            }
        }
    }
    class State {
        public Bits Closed;
        public int L,R,Score;
        public bool Left;
        public State Parent;
    }
    static Bits[] balls = new Bits[256];
    static long expansions;
    static bool Adjacent(int x,int y) {int z=x^y; return x>=0 && y>=0 && z>0 && (z&(z-1))==0;}
    static int Mobility(int a,int other,Bits used) {
        if(a<0) return 0;
        int n=0;
        for(int j=0;j<8;j++){
            int v=a^(1<<j);
            if(!used.Has(v) && !Adjacent(other,v))n++;
        }
        return n;
    }
    static int[] Rebuild(int[] p,State state) {
        List<int> l=new List<int>(), r=new List<int>();
        while(state.Parent!=null){
            if(state.Left)l.Add(256+state.L); else r.Add(256+state.R);
            state=state.Parent;
        }
        l.AddRange(p); r.Reverse(); l.AddRange(r); return l.ToArray();
    }
    static int[] Beam(int[] p,int width,Random rng,Stopwatch timer,int milliseconds) {
        State s=new State();
        int last=p.Length-1;
        for(int i=0;i<p.Length;i++){
            int x=p[i];
            if(x<256) s.Closed.Put(x);
            else if(i!=0 && i!=last) s.Closed.Merge(balls[x-256]);
            else s.Closed.Put(x-256);
        }
        s.L=p[0]-256; s.R=p[last]-256;
        List<State> frontier=new List<State>{s}; State best=s;
        int noise=rng.Next(15,100),density=rng.Next(2,12);
        while(frontier.Count>0 && timer.ElapsedMilliseconds<milliseconds){
            List<State> next=new List<State>();
            HashSet<ulong> seen=new HashSet<ulong>();
            foreach(State a in frontier) {
                expansions++;
                for(int side=0;side<2;side++) {
                    bool left=side==0;
                    int tip=left?a.L:a.R, other=left?a.R:a.L;
                    if(tip<0) continue;
                    Bits blocked=a.Closed; blocked.Merge(balls[tip]);
                    for(int k=0;k<8;k++) {
                        int v=tip^(1<<k);
                        if(a.Closed.Has(v) || Adjacent(other,v)) continue;
                        int l=left?v:a.L, r=left?a.R:v;
                        if(!seen.Add(blocked.Hash(l,r))) continue;
                        int ml=Mobility(l,r,blocked), mr=Mobility(r,l,blocked);
                        int score=(256-blocked.Count())*density+Math.Min(2,ml)*10+Math.Min(2,mr)*10+rng.Next(noise);
                        next.Add(new State{L=l,R=r,Closed=blocked,Parent=a,Left=left,Score=score});
                    }
                }
            }
            next.Sort((x,y)=>y.Score.CompareTo(x.Score));
            if(next.Count>width)next.RemoveRange(width,next.Count-width);
            if(next.Count>0)best=next[0]; frontier=next;
        }
        return Rebuild(p,best);
    }
    static int[] Trim(int[] p,Random rng) {
        int first=Array.FindIndex(p,v=>v<256), last=Array.FindLastIndex(p,v=>v<256);
        int lim=rng.Next(3)==0?36:12;
        int left=Math.Min(Math.Max(0,first-1),lim);
        int right=Math.Min(Math.Max(0,p.Length-2-last),lim);
        int l=rng.Next(left+1),r=rng.Next(right+1);
        return p.Skip(l).Take(p.Length-l-r).ToArray();
    }
    // Change a whole internal bridge or a short section of an opposite arm.
    static int[] Reroute(int[] p,Random rng) {
        var runs=new List<int[]>();
        for(int i=0;i<p.Length;) {
            if(p[i]<256){i++;continue;}
            int j=i;while(j+1<p.Length && p[j+1]>=256)j++;
            if(j-i>=2)runs.Add(new[]{i,j});i=j+1;
        }
        if(runs.Count==0)return p;
        int[] run=runs[rng.Next(runs.Count)];int a=run[0],b=run[1];
        if(b-a>=7 && (a==0 || b==p.Length-1 || rng.Next(2)==0)){
            int length=rng.Next(3,Math.Min(b-a,17)+1);
            a=rng.Next(a,b-length+1); b=a+length;
        }
        int root=p[a]-256, goal=p[b]-256;
        Bits unavailable=new Bits();
        for(int i=0;i<p.Length;i++) {
            if(i>=a && i<=b)continue;
            if(p[i]<256)unavailable.Put(p[i]);
            else unavailable.Merge(balls[p[i]-256]);
        }
        var walk=new List<int>{root};int[] best=null;
        int budget=1100, limit=Math.Min(40,b-a+10), offset=rng.Next(8),step=2*rng.Next(4)+1;
        Action<int,Bits> visit=null;
        visit=(tip,blocked)=>{
            if(--budget<=0)return;
            if(Adjacent(tip,goal)){
                if(walk.Count>=b-a && (best==null || walk.Count+1>best.Length))
                    best=walk.Concat(new[]{goal}).ToArray();
                return;
            }
            if(walk.Count>=limit)return;
            Bits next=blocked;next.Merge(balls[tip]);
            for(int d=0;d<8 && budget>0;d++){
                int v=tip^(1<<((offset+step*d)&7));
                if(blocked.Has(v)||v==root||v==goal)continue;
                walk.Add(v);visit(v,next);walk.RemoveAt(walk.Count-1);
            }
        };
        visit(root,unavailable);
        if(best==null)return p;
        return p.Take(a).Concat(best.Select(x=>x+256)).Concat(p.Skip(b+1)).ToArray();
    }
    static void Main(string[] args) {
        int[][] seeds=File.ReadAllLines(args[0]).Select(line=>line.Split(',').Select(int.Parse).ToArray()).ToArray();
        int width=int.Parse(args[2]), ms=int.Parse(args[3])*1000;
        var rng=new Random(int.Parse(args[4])); var timer=Stopwatch.StartNew();
        for(int x=0;x<256;x++){balls[x].Put(x);for(int k=0;k<8;k++)balls[x].Put(x^(1<<k));}
        int[][] elite=(int[][])seeds.Clone(); int champ=0,round=0;
        while(timer.ElapsedMilliseconds<ms) {
            int i;
            if(round%4==0) i=champ;
            else if(round<seeds.Length) i=round;
            else if(round%3==0) i=rng.Next(seeds.Length);
            else {
                i=rng.Next(seeds.Length);
                for(int h=0;h<5;h++){int j=rng.Next(seeds.Length);if(elite[j].Length>elite[i].Length)i=j;}
            }
            int[] basePath=elite[i];
            if(round%3!=1)basePath=Reroute(basePath,rng);
            if(basePath.Length>elite[i].Length)elite[i]=basePath;
            int[] start=(round%4==0 || round>=seeds.Length) ? Trim(basePath,rng) : basePath;
            int[] result=Beam(start,width,rng,timer,ms);
            if(result.Length>=elite[i].Length) elite[i]=result;
            if(elite[i].Length>elite[champ].Length)champ=i;
            round++;
        }
        File.WriteAllLines(args[1],new[]{champ+" "+round+" "+expansions,string.Join(",",elite[champ])});
    }
}
