using System;
using System.Collections.Generic;
using System.IO;

class SectionCatalogue
{
    static ulong[][] permuted=new ulong[720][];
    static int[][] permutation=new int[720][];
    static readonly ulong[] low={0x5555555555555555UL,0x3333333333333333UL,0x0f0f0f0f0f0f0f0fUL,0x00ff00ff00ff00ffUL,0x0000ffff0000ffffUL,0x00000000ffffffffUL};
    static int permutations=0;
    class Canon { public ulong Mask; public List<int> Maps=new List<int>(); }
    static Dictionary<ulong,Canon> cache=new Dictionary<ulong,Canon>();
    static Dictionary<ulong,Dictionary<ulong,ushort>> catalogue=new Dictionary<ulong,Dictionary<ulong,ushort>>();
    static Dictionary<ulong,int> stabilisers=new Dictionary<ulong,int>();
    static int Pop(ulong x) {
        x-=((x>>1)&0x5555555555555555UL);
        x=(x&0x3333333333333333UL)+((x>>2)&0x3333333333333333UL);
        x=(x+(x>>4))&0x0f0f0f0f0f0f0f0fUL;
        return (int)((x*0x0101010101010101UL)>>56);
    }
    static ulong Flip(ulong x,int j) {int d=1<<j;return ((x&low[j])<<d)|((x>>d)&low[j]);}
    static void Make(int[] axes,int pos,int used) {
        if(pos<6) {
            for(int k=0;k<6;k++) if((used&(1<<k))==0) {
                axes[pos]=k;Make(axes,pos+1,used|(1<<k));
            }
            return;
        }
        int id=permutations++;permutation[id]=(int[])axes.Clone();
        ulong[] table=new ulong[8*256];permuted[id]=table;int[] destination=new int[64];
        for(int v=0;v<64;v++) for(int i=0;i<6;i++) if((v&(1<<i))!=0) destination[v]|=1<<axes[i];
        for(int k=0;k<8;k++) for(int b=0;b<8;b++) {
            ulong value=1UL<<destination[k*8+b];
            for(int rest=0;rest<(1<<b);rest++) table[256*k+(1<<b)+rest]=table[256*k+rest]|value;
        }
    }
    static ulong Permute(ulong x,int p) {
        ulong[] tab=permuted[p];ulong result=0;
        for(int i=0;i<8;i++) {result|=tab[256*i+(int)(x&255)];x>>=8;}
        return result;
    }
    static ulong Apply(ulong x,int move) {
        x=Permute(x,move>>6);
        for(int j=0;j<6;j++) if((move&(1<<j))!=0) x=Flip(x,j);
        return x;
    }
    static Canon Canonical(ulong x) {
        Canon result;if(cache.TryGetValue(x,out result)) return result;
        ulong tight=0,one=0;
        for(int j=0;j<6;j++) {ulong n=x&Flip(x,j);tight|=one&n; one|=n;}
        ulong[] keys=new ulong[6]; int[] smaller=new int[6];
        for(int j=0;j<6;j++) {
            int[] val=new int[2];
            for(int b=0;b<2;b++) {
                ulong side=b==0?low[j]:~low[j];
                val[b]=(Pop(x&side)<<12)|(Pop(tight&side)<<6)|Pop(one&side);
            }
            int a=Math.Min(val[0],val[1]),bigger=Math.Max(val[0],val[1]);
            keys[j]=((ulong)a<<26)|((ulong)bigger<<7)|(uint)Pop(x&Flip(x,j));
            smaller[j]=val[0]==val[1]?-1:(val[0]<val[1]?0:1);
        }
        ulong[] sorted=(ulong[])keys.Clone();Array.Sort(sorted);
        result=new Canon{Mask=ulong.MaxValue};
        for(int p=0;p<720;p++) {
            int[] d=permutation[p];int forced=0,ties=0;bool ok=true;
            for(int j=0;j<6;j++) {
                if(keys[j]!=sorted[d[j]]) {ok=false;break;}
                if(smaller[j]<0) ties|=1<<d[j];
                else if(smaller[j]==1) forced|=1<<d[j];
            }
            if(!ok) continue;
            ulong image=Permute(x,p);
            for(int subset=ties;;subset=(subset-1)&ties) {
                int t=forced|subset;ulong y=image;
                for(int j=0;j<6;j++) if((t&(1<<j))!=0)y=Flip(y,j);
                if(y<=result.Mask) {
                    if(y<result.Mask) {result.Mask=y;result.Maps.Clear();}
                    result.Maps.Add((p<<6)|t);
                }
                if(subset==0)break;
            }
        }
        cache[x]=result;return result;
    }
    static void Register(ulong first,ulong second,int layer) {
        Canon c=Canonical(first);Dictionary<ulong,ushort> options;
        if(!catalogue.TryGetValue(c.Mask,out options)) {
            catalogue.Add(c.Mask,options=new Dictionary<ulong,ushort>());stabilisers[c.Mask]=c.Maps.Count;
        }
        ushort old;
        if(options.TryGetValue(Apply(second,c.Maps[0]),out old)) {
            if(old!=layer) throw new Exception("Two distinct layer orbits coincide");
            return;
        }
        foreach(int transform in c.Maps) options[Apply(second,transform)]=(ushort)layer;
    }
    static void Main(string[] args) {
        Make(new int[6],0,0);int processed=0;
        using(var chart=new StreamWriter(args[2])) foreach(string line in File.ReadLines(args[0])) {
            string[] fields=line.Split(' ');ulong a=ulong.Parse(fields[0]),b=ulong.Parse(fields[1]);int low, high;
            for(int j=0;j<7;j++) {
                ulong[] face={0,0};
                for(int x=0;x<128;x++) if((((x<64?a:b)>>(x&63))&1)!=0) {
                    low=(1<<j)-1;high=x>>(j+1);face[(x>>j)&1]|=1UL<<((x&low)|(high<<j));
                }
                Register(face[0],face[1],processed);Register(face[1],face[0],processed);
                for(int k=0;k<2;k++) {
                    Canon c=Canonical(face[k]);
                    chart.WriteLine("{0} {1} {2} {3} {4}",processed,j,k,c.Mask,c.Maps[0]);
                }
            }
            processed++;
        }
        List<ulong> keys=new List<ulong>(catalogue.Keys);keys.Sort();
        long total=0,weighted=0;
        using(BinaryWriter writer=new BinaryWriter(File.Create(args[1]))) {
            writer.Write(keys.Count);
            foreach(ulong key in keys) {
                List<ulong> rows=new List<ulong>(catalogue[key].Keys);rows.Sort();int cnt=rows.Count;
                writer.Write(key);writer.Write(stabilisers[key]);writer.Write(cnt);
                foreach(ulong row in rows) {writer.Write(row);writer.Write(catalogue[key][row]);}
                total+=cnt;weighted+=(long)cnt*(46080/stabilisers[key]);
            }
        }
        if(weighted!=397775616) throw new Exception("Labelled seven-cube count differs: "+weighted);
        Console.WriteLine("Layers {0}, distinct input sections {1}, section classes {2}, ordered completions {3}, labelled {4}",processed,cache.Count,keys.Count,total,weighted);
    }
}
