using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;

class FacetRun {
    struct Bits {
        public ulong a,b,c,d;
        public Bits(ulong p,ulong q,ulong r,ulong s){a=p;b=q;c=r;d=s;}
        public static Bits operator &(Bits x,Bits y){return new Bits(x.a&y.a,x.b&y.b,x.c&y.c,x.d&y.d);}
        public static Bits operator |(Bits x,Bits y){return new Bits(x.a|y.a,x.b|y.b,x.c|y.c,x.d|y.d);}
        public static Bits operator ~(Bits x){return new Bits(~x.a,~x.b,~x.c,~x.d);}
        public bool Empty(){return (a|b|c|d)==0;}
        public bool Has(int v){
            ulong word=v<64?a:v<128?b:v<192?c:d;return (word&(1UL<<(v&63)))!=0;
        }
        public int Count(){return Pop(a)+Pop(b)+Pop(c)+Pop(d);}
    }
    class Job {
        public int id,end,need,upper;public Bits sites;
        public int[] best;public long total;public bool done;
    }
    static int Pop(ulong x){
        x-=((x>>1)&0x5555555555555555UL);x=(x&0x3333333333333333UL)+((x>>2)&0x3333333333333333UL);
        return (int)((((x+(x>>4))&0x0F0F0F0F0F0F0F0FUL)*0x0101010101010101UL)>>56);
    }
    static ulong Nearby(ulong x){
        return ((x&0x5555555555555555UL)<<1)|((x>>1)&0x5555555555555555UL)|
               ((x&0x3333333333333333UL)<<2)|((x>>2)&0x3333333333333333UL)|
               ((x&0x0F0F0F0F0F0F0F0FUL)<<4)|((x>>4)&0x0F0F0F0F0F0F0F0FUL)|
               ((x&0x00FF00FF00FF00FFUL)<<8)|((x>>8)&0x00FF00FF00FF00FFUL)|
               ((x&0x0000FFFF0000FFFFUL)<<16)|((x>>16)&0x0000FFFF0000FFFFUL)|
               (x<<32)|(x>>32);
    }
    static Bits Flood(int v,Bits available){
        Bits front=one[v],seen=front;
        while(!front.Empty()){
            Bits next=new Bits(Nearby(front.a)|front.b|front.c,Nearby(front.b)|front.a|front.d,
                               Nearby(front.c)|front.a|front.d,Nearby(front.d)|front.b|front.c);
            front=next&available&~seen;seen=seen|front;
        }
        return seen;
    }
    static int[] square=new int[65536],weights=new int[256],path=new int[256];
    static Bits[] one=new Bits[256],near=new Bits[256];
    static Bits even;
    static void Setup(){
        for(int v=0;v<256;v++){
            ulong b=1UL<<(v&63);one[v]=new Bits(v<64?b:0,v>=64&&v<128?b:0,v>=128&&v<192?b:0,v>=192?b:0);
            if(v>0)weights[v]=weights[v>>1]+(v&1);
            if(weights[v]%2==0)even=even|one[v];
        }
        for(int v=0;v<256;v++)for(int i=0;i<8;i++)near[v]=near[v]|one[v^(1<<i)];
        // Exact upper bound for a subset inducing a forest of maximum degree two in Q4.
        for(int m=1;m<65536;m++){
            int conflict=0,cycles=0;
            for(int v=0;v<16 && conflict==0;v++)if((m&(1<<v))!=0){
                int count=0,bad=1<<v;
                for(int j=0;j<4;j++){int w=v^(1<<j);if((m&(1<<w))!=0 && count<3){bad|=1<<w;count++;}}
                if(count==3)conflict=bad;
            }
            if(conflict!=0){for(int v=0;v<16;v++)if((conflict&(1<<v))!=0)square[m]=Math.Max(square[m],square[m^(1<<v)]);continue;}
            int left=m;
            while(left!=0){
                int pending=left&-left;left^=pending;bool allTwo=true;
                while(pending!=0){
                    int bit=pending&-pending;pending^=bit;int v=0;while((1<<v)!=bit)v++;
                    int deg=0;
                    for(int j=0;j<4;j++){
                        int w=1<<(v^(1<<j));if((m&w)!=0)deg++;
                        if((left&w)!=0){left^=w;pending|=w;}
                    }
                    if(deg!=2)allTwo=false;
                }
                if(allTwo)cycles++;
            }
            square[m]=Pop((ulong)m)-cycles;
        }
    }
    static int Bound4(ulong x){
        return square[(int)(x&65535)]+square[(int)((x>>16)&65535)]+
               square[(int)((x>>32)&65535)]+square[(int)(x>>48)];
    }
    static int Bound(int v,Bits q,int end){
        int total=q.Count(),same=(q&(weights[v]%2==0?even:~even)).Count(),opp=total-same;
        int parity=end<0?Math.Min(2*same,2*opp+1):
            (weights[v^end]%2==0?2*Math.Min(same-1,opp)+1:2*Math.Min(same,opp));
        return Math.Min(parity,Bound4(q.a)+Bound4(q.b)+Bound4(q.c)+Bound4(q.d));
    }
    static int[] Shortest(Job j){
        if(j.end<0)return new[]{0};
        int[] pre=Enumerable.Repeat(-1,256).ToArray(),order=new int[256];
        int n=1;pre[0]=0;
        for(int k=0;k<n;k++)for(int d=0;d<8;d++){
            int w=order[k]^(1<<d);if(pre[w]<0 && j.sites.Has(w)){pre[w]=order[k];order[n++]=w;}
        }
        if(pre[j.end]<0)return new int[0];
        var path=new List<int>();int v=j.end;
        while(v!=0){path.Add(v);v=pre[v];}
        path.Add(0);path.Reverse();return path.ToArray();
    }
    static Job job;
    static int nodes,limit;
    static bool truncated;
    static Random rng;
    static Stopwatch timer;
    static int seconds;
    static void Record(int len){if(len>job.best.Length){job.best=new int[len];Array.Copy(path,job.best,len);}}
    static void Visit(int v,int len,Bits avail){
        if(nodes>=limit || (nodes%512==0 && timer.Elapsed.TotalSeconds>=seconds)){truncated=true;return;}
        nodes++;path[len-1]=v;
        if(job.end<0)Record(len);
        if(v==job.end){Record(len);return;}
        if(job.end>=0 && near[v].Has(job.end)){
            if(avail.Has(job.end)){path[len]=job.end;Record(len+1);}
            return;
        }
        if(job.best.Length>=job.need || job.best.Length==job.upper)return;
        Bits reach=Flood(v,avail);
        if(job.end>=0 && !reach.Has(job.end))return;
        if(len-1+Bound(v,reach,job.end)<=job.best.Length)return;
        Bits moves=near[v]&reach, left=reach&~near[v]&~one[v];
        int offset=rng.Next(8);
        for(int j=0;j<8;j++){
            int w=v^(1<<((j+offset)%8));
            if(!moves.Has(w))continue;
            Visit(w,len+1,left|one[w]);
            if(truncated || job.best.Length>=job.need || job.best.Length==job.upper)return;
        }
    }
    static void Main(string[] args){
        Setup();
        var jobs=new List<Job>();
        foreach(string l in File.ReadLines(args[0])){
            string[] s=l.Split(' ');Job j=new Job{id=int.Parse(s[0]),end=int.Parse(s[1]),need=int.Parse(s[2])};
            foreach(string v in s[3].Split(','))j.sites=j.sites|one[int.Parse(v)];
            j.best=Shortest(j);j.upper=Bound(0,j.sites,j.end);jobs.Add(j);
        }
        timer=Stopwatch.StartNew();seconds=int.Parse(args[2]);int seed=int.Parse(args[3]);
        foreach(int budget in Array.ConvertAll(args[1].Split(','),int.Parse))foreach(Job j in jobs){
            if(j.done)continue;
            job=j;limit=budget;nodes=0;truncated=false;rng=new Random(seed+j.id+budget);
            if(j.best.Length==0 || j.best.Length==j.upper)j.done=true;
            else{
                Visit(0,1,j.sites);
                j.done=!truncated || j.best.Length==j.upper;
            }
            j.total+=nodes;
            string status=j.best.Length>=j.need?"witness":j.done?"exact":j.upper<j.need?"capacity":"open";
            Console.WriteLine(j.id+"|"+status+"|"+j.upper+"|"+j.total+"|"
                  +string.Join(",",Array.ConvertAll(j.best,v=>v.ToString())));
            if(status=="witness")return;
            if(timer.Elapsed.TotalSeconds>=seconds)return;
        }
    }
}
