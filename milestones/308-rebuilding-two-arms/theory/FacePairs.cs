using System;
using System.Collections.Generic;
using System.IO;

class FacePairs
{
    const int N = 1 << 16;
    static int[] size = new int[N], tight = new int[N], components = new int[N];
    static int[][] component = new int[N][];
    static int[] near = new int[16], index = new int[N], orbit = new int[N];
    static List<int> forests = new List<int>();
    static List<int[]> group = new List<int[]>();
    static int[] parent = new int[32];

    static void MakeGroup(int[] permutation, int depth, int used)
    {
        if (depth < 4)
        {
            for (int i = 0; i < 4; ++i)
                if ((used & (1 << i)) == 0)
                {
                    permutation[depth] = i;
                    MakeGroup(permutation, depth+1, used | (1 << i));
                }
            return;
        }
        for (int t = 0; t < 16; ++t)
        {
            int[] map = new int[16];
            for (int v = 0; v < 16; ++v)
            {
                int image = t;
                for (int i = 0; i < 4; ++i)
                    if ((v & (1 << i)) != 0) image ^= 1 << permutation[i];
                map[v] = 1 << image;
            }
            group.Add(map);
        }
    }

    static void MakeForests()
    {
        for (int v = 0; v < 16; ++v)
        {
            index[1 << v] = v;
            for (int i = 0; i < 4; ++i) near[v] |= 1 << (v ^ (1 << i));
        }
        for (int mask = 1; mask < N; ++mask) size[mask] = size[mask & (mask-1)] + 1;
        for (int mask = 0; mask < N; ++mask)
        {
            int[] labels = new int[16];
            int edges = 0, remaining = mask, count = 0;
            bool valid = true;
            while (remaining != 0 && valid)
            {
                int front = remaining & -remaining;
                while (front != 0)
                {
                    int bit = front & -front, v = index[bit];
                    remaining ^= bit;
                    labels[v] = count;
                    int degree = size[near[v] & mask];
                    if (degree > 2) { valid = false; break; }
                    if (degree == 2) tight[mask] |= bit;
                    edges += degree;
                    front = (front ^ bit) | (near[v] & remaining);
                }
                ++count;
            }
            if (valid && edges/2 == size[mask]-count)
            {
                components[mask] = count; component[mask] = labels; forests.Add(mask);
            }
        }
    }

    static int Root(int x)
    {
        while (parent[x] != x) x = parent[x];
        return x;
    }

    static void Main(string[] args)
    {
        MakeForests();
        MakeGroup(new int[4], 0, 0);
        var representatives = new List<int>();
        var seen = new bool[N];
        foreach (int a in forests)
        {
            if (seen[a]) continue;
            representatives.Add(a);
            foreach (int[] map in group)
            {
                int mapped = 0;
                for (int bits=a; bits!=0; bits &= bits-1) mapped |= map[index[bits & -bits]];
                if (!seen[mapped]) { ++orbit[a]; seen[mapped] = true; }
            }
        }
        long[,,] counts = new long[17,17,9];
        long[,,] witness = new long[17,17,9];
        foreach (int a in representatives)
        foreach (int b in forests)
        {
            int cross = a & b;
            if ((cross & (tight[a] | tight[b])) != 0) continue;
            bool cyclic = false;
            int total = components[a] + components[b], crossing = size[cross];
            if (crossing > 1)
            {
                for (int i=0; i<total; ++i) parent[i]=i;
                for (int bits=cross; bits!=0; bits &= bits-1)
                {
                    int v=index[bits & -bits], x=Root(component[a][v]), y=Root(components[a]+component[b][v]);
                    if (x==y) { cyclic=true; break; }
                    parent[y]=x;
                }
            }
            if (cyclic) continue;
            int vertices=size[a]+size[b], c=total-crossing;
            if (counts[vertices,c,crossing]==0) witness[vertices,c,crossing]=a | ((long)b<<16);
            counts[vertices,c,crossing] += orbit[a];
        }
        using (var stream=new StreamWriter(args[0]))
        {
            stream.WriteLine("{0} {1} {2}",forests.Count,representatives.Count,group.Count);
            for(int v=0;v<=16;++v) for(int c=0;c<=16;++c) for(int e=0;e<=8;++e)
                if(counts[v,c,e]>0) stream.WriteLine("{0} {1} {2} {3} {4}",v,c,e,counts[v,c,e],witness[v,c,e]);
        }
    }
}
