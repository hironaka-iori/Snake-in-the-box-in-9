using System;
using System.Collections.Generic;
using System.IO;

class DirectFaces
{
    static int[] index=new int[1<<16], pop=new int[1<<16];
    static uint[] adjacent=new uint[32];

    static int Count(uint bits) { return pop[bits & 65535] + pop[bits >> 16]; }
    static uint First(uint bits) { return bits & (~bits+1u); }
    static int Vertex(uint bit) { return bit < 65536 ? index[bit] : 16 + index[bit>>16]; }

    static int Paths(uint occupied)
    {
        uint unseen=occupied;
        int components=0;
        while(unseen!=0)
        {
            uint fron=First(unseen);
            bool end=false;
            while(fron!=0)
            {
                uint bit=First(fron), neighbourhood=adjacent[Vertex(bit)] & occupied;
                int deg=Count(neighbourhood);
                if(deg>2) return -1;
                if(deg<2) end=true;
                unseen &= ~bit;
                fron=(fron ^ bit) | (unseen & neighbourhood);
            }
            if(!end) return -1;
            ++components;
        }
        return components;
    }

    static void Main(string[] args)
    {
        for(int i=0;i<16;++i) index[1<<i]=i;
        for(int i=1;i<65536;++i) pop[i]=1+pop[i & (i-1)];
        for(int v=0;v<32;++v) for(int j=0;j<5;++j) adjacent[v] |= 1u << (v ^ (1<<j));
        var layers=new List<uint>();
        for(uint m=0;m<65536;++m)
            if(pop[m]>=7 && pop[m]<=8 && Paths(m)>=0) layers.Add(m);
        var table=new int[17,17,9];
        var saturated=new List<uint>();
        foreach(uint a in layers) foreach(uint b in layers)
        {
            int v=pop[a]+pop[b];
            if(v<15) continue;
            uint selected=a | (b<<16);
            int c=Paths(selected);
            if(c<0) continue;
            ++table[v,c,pop[a & b]];
            if(v==16) saturated.Add(selected);
        }
        using(var writer=new StreamWriter(args[0]))
        {
            for(int v=15;v<=16;++v) for(int c=1;c<=16;++c) for(int h=0;h<=8;++h)
                if(table[v,c,h]>0) writer.WriteLine("{0} {1} {2} {3}",v,c,h,table[v,c,h]);
        }
        using(var writer=new StreamWriter(args[1]))
            foreach(uint s in saturated) writer.WriteLine(s);
    }
}
