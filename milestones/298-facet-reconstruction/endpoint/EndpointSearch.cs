using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

// Solve the mutable facet. A component of the occupied frozen facet is one node.
// Branch labels in the certificate are full cube vertices, selected child first.
class EndpointSearch
{
    static int dimension, size, axis, frozen, fixedCount, components, goal, limit, nodes;
    static int[][] neighbours;
    static int[] frozenVertex, mutableVertex, contact, frozenDegree, colour, parent;
    static int[] degree, available, change;
    static bool[] donor, occupied;
    static int[] witness;
    static List<short> tree;

    static int Find(int x)
    {
        while (x != parent[x]) { parent[x] = parent[parent[x]]; x = parent[x]; }
        return x;
    }

    static bool Join(int x, int y)
    {
        int a = Find(x), b = Find(y);
        if (a == b) return false;
        parent[a] = b;
        return true;
    }

    static void ResetComponents()
    {
        for (int i=0; i<parent.Length; ++i) parent[i] = i;
    }

    static void Require(int x, int value)
    {
        change[x] |= value;
    }

    static void SavePath(byte[] state, int total)
    {
        bool[] selected = new bool[2*size];
        for (int i=0; i<size; ++i) {
            selected[frozenVertex[i]] = occupied[i];
            selected[mutableVertex[i]] = state[i] == 1;
        }
        int start = -1;
        for (int v=0; v<selected.Length && start<0; ++v) if (selected[v]) {
            int deg=0;
            for (int j=0; j<dimension; ++j) if (selected[v^(1<<j)]) ++deg;
            if (deg==1) start=v;
        }
        if (start<0) throw new InvalidDataException("The connected vertex set has no endpoint");
        witness = new int[total];
        int old = -1, cur = start;
        for (int i=0; i<total; ++i) {
            if (cur<0) throw new InvalidDataException("Truncated path");
            witness[i]=cur;
            int next=-1;
            for (int j=0; j<dimension; ++j) {
                int w=cur^(1<<j);
                if (w!=old && selected[w]) { next=w; break; }
            }
            old=cur; cur=next;
        }
        if (cur!=-1) throw new InvalidDataException("Incorrect path size");
    }

    // Values 0, 1, 2 denote free, selected, absent.
    static int Reduce(byte[] state)
    {
        while (true) {
            Array.Clear(change,0,size);
            ResetComponents();
            int possible=0, even=0, forcedEnds=0, selected=fixedCount, fixedGroups=components;
            for (int x=0; x<size; ++x) {
                if (occupied[x]) {
                    ++possible; if (colour[frozenVertex[x]]==0) ++even;
                    if (frozenDegree[x]==0 || (frozenDegree[x]==1 && state[x]==2)) ++forcedEnds;
                }
                if (state[x]==2) continue;
                ++possible; if (colour[mutableVertex[x]]==0) ++even;
                int req=occupied[x]?1:0, avail=req;
                foreach (int y in neighbours[x]) {
                    if (state[y]!=2) ++avail;
                    if (state[y]==1) ++req;
                }
                degree[x]=req; available[x]=avail;
                if (state[x]==1) {
                    if (req>2 || avail==0) return -1;
                    if (avail==1) ++forcedEnds;
                    ++selected; ++fixedGroups;
                    if (contact[x]>=0) { Join(x,size+contact[x]); --fixedGroups; }
                    foreach (int y in neighbours[x]) if (y<x && state[y]==1) {
                        if (!Join(x,y)) return -1;
                        --fixedGroups;
                    }
                }
            }
            if (Math.Min(possible,2*Math.Min(even,possible-even)+1)<goal || forcedEnds>2) return -1;
            if (fixedGroups==1 && selected>=goal) { SavePath(state,selected); return -2; }
            for (int x=0; x<size; ++x) if (state[x]!=2) {
                if (state[x]==1) {
                    bool need=available[x]==1 || (forcedEnds==2 && available[x]==2);
                    foreach (int y in neighbours[x]) if (state[y]==0) {
                        if (need) Require(y,1);
                        if (degree[x]==2) Require(y,2);
                    }
                } else {
                    if (degree[x]>2 || available[x]==0 || (forcedEnds==2 && available[x]<2))
                        Require(x,2);
                    if (forcedEnds==2 && occupied[x] && frozenDegree[x]==1) Require(x,1);
                    if (degree[x]==2) {
                        int first=contact[x]>=0 ? Find(size+contact[x]) : -1;
                        foreach (int y in neighbours[x]) if (state[y]==1) {
                            int other=Find(y);
                            if (first==other) Require(x,2);
                            first=other;
                        }
                    }
                }
            }
            // Reuse the compulsory components and join every still-possible edge.
            for (int x=0; x<size; ++x) if (state[x]!=2) {
                if (contact[x]>=0) Join(x,size+contact[x]);
                foreach (int y in neighbours[x]) if (y<x && state[y]!=2) Join(x,y);
            }
            int root=Find(size);
            for (int c=1; c<components; ++c) if (Find(size+c)!=root) return -1;
            bool changed=false;
            for (int x=0; x<size; ++x) {
                if (state[x]!=2 && Find(x)!=root) Require(x,2);
                if (change[x]==0) continue;
                int value=state[x] | change[x];
                if (value==3) return -1;
                if (state[x]!=value) { state[x]=(byte)value; changed=true; }
            }
            if (changed) continue;
            int best=-1, score=-1;
            for (int x=0; x<size; ++x) if (state[x]==0) {
                int s=degree[x]*8+(dimension-available[x])+2*(donor[mutableVertex[x]]?1:0);
                foreach (int y in neighbours[x]) if (state[y]==1) s+=dimension-available[y];
                if (occupied[x] && frozenDegree[x]==1) s+=250;
                if (s>score) { best=x; score=s; }
            }
            return best;
        }
    }

    static int Search(byte[] state)
    {
        if (nodes>=limit) return 0;
        ++nodes;
        int next=Reduce(state);
        if (next==-2) return 1;
        if (next<0) { tree.Add(-1); return -1; }
        tree.Add((short)mutableVertex[next]);
        byte[] child=(byte[])state.Clone();
        child[next]=1;
        int a=Search(child);
        if (a>=0) return a;
        state[next]=2;
        return Search(state);
    }

    static byte[] Setup(int[] path)
    {
        size=1<<(dimension-1);
        fixedCount=0; components=0;
        neighbours=new int[size][]; frozenVertex=new int[size]; mutableVertex=new int[size];
        contact=Enumerable.Repeat(-1,size).ToArray(); frozenDegree=new int[size];
        donor=new bool[2*size]; occupied=new bool[size]; colour=new int[2*size];
        foreach (int v in path) donor[v]=true;
        for (int v=1; v<2*size; ++v) colour[v]=colour[v>>1]^(v&1);
        byte[] state=new byte[size];
        for (int x=0; x<size; ++x) {
            int low=(1<<axis)-1, v=(x&low)|((x&~low)<<1)|(frozen<<axis);
            frozenVertex[x]=v; mutableVertex[x]=v^(1<<axis);
            occupied[x]=donor[v]; if (occupied[x]) ++fixedCount;
            neighbours[x]=new int[dimension-1];
            for (int j=0; j<dimension-1; ++j) neighbours[x][j]=x^(1<<j);
        }
        for (int x=0; x<size; ++x) if (occupied[x]) {
            frozenDegree[x]=neighbours[x].Count(y=>occupied[y]);
            if (frozenDegree[x]>2) throw new InvalidDataException("Frozen branch");
            if (frozenDegree[x]==2) state[x]=2;
            if (frozenDegree[x]==0) state[x]=1;
            if (contact[x]>=0) continue;
            Queue<int> todo=new Queue<int>();
            contact[x]=components; todo.Enqueue(x);
            while (todo.Count!=0) {
                int u=todo.Dequeue();
                foreach (int v in neighbours[u]) if (occupied[v] && contact[v]<0) {
                    contact[v]=components; todo.Enqueue(v);
                }
            }
            ++components;
        }
        if (fixedCount==0) throw new InvalidDataException("Expected a nonempty frozen donor facet");
        parent=new int[size+components]; change=new int[size]; degree=new int[size]; available=new int[size];
        return state;
    }

    static void Main(string[] args)
    {
        foreach (string line in File.ReadLines(args[0])) {
            string[] col=line.Split(' ');
            dimension=int.Parse(col[1]); axis=int.Parse(col[2]); frozen=int.Parse(col[3]);
            goal=int.Parse(col[4])+1; limit=int.Parse(col[5]);
            int[] p=Array.ConvertAll(col[6].Split(','),int.Parse);
            byte[] state=Setup(p);
            nodes=0; tree=new List<short>(); witness=null;
            int verdict=Search(state);
            string data="-";
            if (verdict<0) {
                byte[] raw=new byte[2*tree.Count];
                Buffer.BlockCopy(tree.ToArray(),0,raw,0,raw.Length); data=Convert.ToBase64String(raw);
            } else if (verdict>0) data=string.Join(",",witness);
            Console.WriteLine(col[0]+" "+verdict+" "+nodes+" "+data); Console.Out.Flush();
            if (dimension==9 && goal>=193 && verdict>0) break;
        }
    }
}
