using System;
using System.Collections.Generic;
using System.IO;

class Facet122
{
    struct Bits
    {
        public ulong lo, hi;
        public Bits(ulong a, ulong b) { lo=a; hi=b; }
        public static Bits operator &(Bits a,Bits b) { return new Bits(a.lo&b.lo,a.hi&b.hi); }
        public static Bits operator |(Bits a,Bits b) { return new Bits(a.lo|b.lo,a.hi|b.hi); }
        public static Bits operator ^(Bits a,Bits b) { return new Bits(a.lo^b.lo,a.hi^b.hi); }
        public static Bits operator ~(Bits a) { return new Bits(~a.lo,~a.hi); }
        public bool Any { get { return (lo|hi)!=0; } }
        public int Count { get { return Pop(lo)+Pop(hi); } }
        public bool Has(int v) { return (((v<64?lo:hi)>>(v&63))&1)!=0; }
        public int First { get { return lo!=0?First64(lo):64+First64(hi); } }
        public Bits Shift(int j) {
            if(j==6) return new Bits(hi,lo);
            ulong m=low[j]; int s=1<<j;
            return new Bits(((lo&m)<<s)|((lo>>s)&m),((hi&m)<<s)|((hi>>s)&m));
        }
    }

    static readonly ulong[] low={0x5555555555555555UL,0x3333333333333333UL,
        0x0f0f0f0f0f0f0f0fUL,0x00ff00ff00ff00ffUL,0x0000ffff0000ffffUL,0x00000000ffffffffUL};
    static readonly int[] first=new int[65536];
    static readonly Bits[] bit=new Bits[128], adjacent=new Bits[128];
    static readonly int[] queue=new int[256];
    static int Pop(ulong x) {
        x-=((x>>1)&0x5555555555555555UL);
        x=(x&0x3333333333333333UL)+((x>>2)&0x3333333333333333UL);
        x=(x+(x>>4))&0x0f0f0f0f0f0f0f0fUL;
        return (int)((x*0x0101010101010101UL)>>56);
    }
    static int First64(ulong x) {
        int k=0;
        if((uint)x==0) { x>>=32; k=32; }
        if((x&65535)==0) { x>>=16; k+=16; }
        return k+first[x&65535];
    }
    static Bits Tight(Bits mask) {
        Bits one=new Bits(),two=new Bits();
        for(int j=0;j<7;j++) {
            Bits neighbours=mask&mask.Shift(j);
            two|=one&neighbours; one|=neighbours;
        }
        return two;
    }
    // Original graph components can only disappear if every one of their
    // vertices is removed. Subsequent additions can merge at most one each.
    static int Classify(Bits a,Bits b) {
        List<int> sizes=new List<int>(); List<int[]> parts=new List<int[]>();
        Bits[] rest={a,b};
        while(rest[0].Any || rest[1].Any) {
            int side=rest[0].Any?0:1, v=rest[side].First;
            int h=0,t=1;queue[0]=128*side+v;rest[side]^=bit[v];
            while(h<t) {
                int q=queue[h++];int s=q>>7,w=q&127;
                Bits n=adjacent[w]&rest[s];rest[s]^=n;
                while(n.Any) { int u=n.First;n^=bit[u];queue[t++]=128*s+u; }
                if(rest[1-s].Has(w)) { rest[1-s]^=bit[w];queue[t++]=128*(1-s)+w; }
            }
            sizes.Add(t);
            int[] part=new int[t];Array.Copy(queue,part,t);parts.Add(part);
        }
        sizes.Sort();int deleted=0,removed=0,shorts=0;
        foreach(int size in sizes) {
            if(size<=2) shorts++;
            if(deleted+size<=8) {deleted+=size;removed++;}
        }
        if(sizes.Count-removed-2>24 || shorts-removed-4>2) return 0;
        Bits ta=Tight(a), tb=Tight(b);
        if((ta&b).Count>16 || (tb&a).Count>16 || !CanRepair(a,b,4,4)) return 0;
        if(sizes[sizes.Count-1]>16) throw new Exception("Component exceeds the direct subset bound");
        return ComponentOptions(parts)?2:1;
    }
    static bool ComponentOptions(List<int[]> parts) {
        // For each pair of layer deletion counts and each resulting
        // component count, retain the least number of paths of order <=2.
        const int width=27, impossible=100;
        int[] dp=new int[5*5*width];
        for(int i=0;i<dp.Length;i++) dp[i]=impossible;
        dp[0]=0;
        foreach(int[] part in parts) {
            int m=part.Length, full=(1<<m)-1, upper=0;
            int[] near=new int[m];
            for(int i=0;i<m;i++) {
                if(part[i]>=128) upper|=1<<i;
                for(int j=0;j<m;j++)
                    if(Pop((ulong)(part[i]^part[j]))==1) near[i]|=1<<j;
            }
            int[] local=new int[5*5*width];
            for(int i=0;i<local.Length;i++) local[i]=impossible;
            for(int holes=0;holes<=full;holes++) {
                int a=Pop((uint)(holes&~upper)),b=Pop((uint)(holes&upper));
                if(a>4 || b>4) continue;
                int kept=full^holes,edges=0, s=0, c=0;
                bool good=true;
                for(int bits=kept;bits!=0;bits&=bits-1) {
                    int v=First64((uint)bits),deg=Pop((uint)(near[v]&kept));
                    if(deg>2) {good=false;break;} edges+=deg;
                }
                if(!good) continue;
                int rest=kept;
                while(rest!=0) {
                    int front=rest&-rest, count=0; rest^=front;
                    while(front!=0) {
                        int v=First64((uint)front);front&=front-1;count++;
                        int more=near[v]&rest;rest^=more;front|=more;
                    }
                    c++; if(count<=2) s++;
                }
                if(Pop((uint)kept)-edges/2!=c || s>6) continue;
                int index=(a*5+b)*width+c;
                if(s<local[index]) local[index]=s;
            }
            int[] next=new int[dp.Length];
            for(int j=0;j<next.Length;j++) next[j]=impossible;
            for(int i=0;i<local.Length;i++) if(local[i]!=impossible) {
                int lc=i%width, lb=i/width%5, la=i/(width*5);
                for(int j=0;j<dp.Length;j++) if(dp[j]!=impossible) {
                    int c=lc+j%width,b=lb+j/width%5,a=la+j/(width*5),s=local[i]+dp[j];
                    if(a>4 || b>4 || c>26 || s>6) continue;
                    int idx=(a*5+b)*width+c;
                    if(s<next[idx]) next[idx]=s;
                }
            }
            dp=next;
        }
        for(int a=3;a<=4;a++) for(int b=3;b<=4;b++) {
            int added=a+b-6;
            for(int c=0;c<=24+added;c++) if(dp[(a*5+b)*width+c]<=2+2*added) return true;
        }
        return false;
    }
    static bool CanRepair(Bits a,Bits b,int da,int db) {
        Bits badA=Tight(a)&b, badB=Tight(b)&a;
        if(badA.Count>3*da+db || badB.Count>3*db+da) return false;
        if(!(badA|badB).Any) return true;
        if(!badA.Any || (badB.Any && (db<da || (da==db && badB.Count>badA.Count)))) {
            Bits t=a;a=b;b=t;t=badA;badA=badB;badB=t;
            int n=da;da=db;db=n;
        }
        int x=badA.First;
        if(db>0 && CanRepair(a,b^bit[x],da,db-1)) return true;
        if(da>0) {
            Bits can=bit[x]|(a&adjacent[x]);
            while(can.Any) {
                int y=can.First;can^=bit[y];
                if(CanRepair(a^bit[y],b,da-1,db)) return true;
            }
        }
        return false;
    }
    static void Main(string[] args) {
        for(int x=1;x<65536;x++) first[x]=(x&1)!=0?0:1+first[x>>1];
        for(int v=0;v<128;v++) bit[v]=v<64?new Bits(1UL<<v,0):new Bits(0,1UL<<(v-64));
        for(int v=0;v<128;v++) for(int j=0;j<7;j++) adjacent[v]|=bit[v^(1<<j)];
        using(StreamWriter output=new StreamWriter(args[1])) foreach(string line in File.ReadLines(args[0])) {
            string[] f=line.Split(' ');
            Bits lower=new Bits(ulong.Parse(f[1]),ulong.Parse(f[2]));
            Bits upper=new Bits(ulong.Parse(f[3]),ulong.Parse(f[4]));
            output.WriteLine(Classify(lower,upper));
        }
    }
}
