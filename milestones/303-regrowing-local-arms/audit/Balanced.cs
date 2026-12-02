using System;
using System.Collections.Generic;
using System.IO;

// The two forbidden sets exclude the corresponding tip. At a balanced pair
// of tail lengths, finish on either side, or add one vertex on each side.
class Balanced {
    struct Change {
        public ulong a,b,c,d;
    }
    static ulong[] left=new ulong[8],right=new ulong[8],near=new ulong[512];
    static int[] path=new int[385];
    static int n,lo,hi;
    static long directed,retained;
    static long[,] placements=new long[193,193];
    static HashSet<string> high=new HashSet<string>();
    static StreamWriter output;

    static Change Add(ulong[] forbidden,int v) {
        int g=v>>6, x=g^1, y=g^2, z=g^4;
        Change old=new Change{a=forbidden[g],b=forbidden[x],c=forbidden[y],d=forbidden[z]};
        ulong bit=1UL<<(v&63);
        forbidden[g]|=near[v];forbidden[x]|=bit;forbidden[y]|=bit;forbidden[z]|=bit;
        return old;
    }
    static void Undo(ulong[] forbidden,int v,Change old) {
        int g=v>>6;
        forbidden[g]=old.a;forbidden[g^1]=old.b;forbidden[g^2]=old.c;forbidden[g^4]=old.d;
    }
    static bool Open(ulong[] excluded,int u) {
        return (excluded[u>>6]&(1UL<<(u&63)))==0;
    }
    static string Word(int start,int end,int step) {
        int[] names=new int[512];int rank=0,length=Math.Abs(end-start);
        char[] word=new char[length];
        for(int i=0;i<length;++i) {
            int axis=path[start]^path[start+step];start+=step;
            if(names[axis]==0)names[axis]=++rank;
            word[i]=(char)('0'+names[axis]-1);
        }
        return new string(word);
    }
    static void Count() {
        int length=hi-lo;
        if(length<190)return;
        ++placements[length,192-lo];
        if(length<191)return;
        string f=Word(lo,hi,1),r=Word(hi,lo,-1),w=String.CompareOrdinal(f,r)<=0?f:r;
        if(high.Add(w)){output.WriteLine("PATH "+w);output.Flush();}
        if(length==192){output.Flush();Environment.Exit(19);}
    }
    static void Pure(bool atLeft) {
        int old=atLeft?path[lo]:path[hi];
        ulong[] blocked=atLeft?left:right;
        for(int j=0;j<9;++j) {
            int v=old^(1<<j);
            if(!Open(blocked,v))continue;
            Change change=Add(blocked,old);
            if(atLeft)path[--lo]=v;else path[++hi]=v;
            Count();
            if(hi-lo<192)Pure(atLeft);
            if(atLeft)++lo;else --hi;
            Undo(blocked,old,change);
        }
    }
    static void Pairs() {
        Count();
        if(hi-lo==192)return;
        Pure(true);Pure(false);
        if(hi-lo>190)return;
        int a=path[lo],b=path[hi];
        for(int i=0;i<9;++i) {
            int x=a^(1<<i);
            if(!Open(left,x))continue;
            Change la=Add(left,a),rx=Add(right,x);
            path[--lo]=x;
            for(int j=0;j<9;++j) {
                int y=b^(1<<j);
                if(!Open(right,y))continue;
                Change rb=Add(right,b),ly=Add(left,y);
                path[++hi]=y;Pairs();--hi;
                Undo(left,y,ly);Undo(right,b,rb);
            }
            ++lo;
            Undo(right,x,rx);Undo(left,a,la);
        }
    }
    public static void Init(string file) {
        output=new StreamWriter(file);
        for(int v=0;v<512;++v) {
            ulong mask=1UL<<(v&63);
            for(int j=0;j<6;++j)mask|=1UL<<((v&63)^(1<<j));
            near[v]=mask;
        }
    }
    public static void Core(int[] vertices,int edges) {
        ++directed;lo=192;hi=192+edges;n=edges;
        Array.Copy(vertices,0,path,lo,edges+1);
        if(String.CompareOrdinal(Word(lo,hi,1),Word(hi,lo,-1))>0)return;
        ++retained;
        Array.Clear(left,0,8);Array.Clear(right,0,8);
        for(int j=0;j<=edges;++j) {
            if(j>0)Add(left,vertices[j]);
            if(j<edges)Add(right,vertices[j]);
        }
        Pairs();
    }
    public static void Finish() {
        for(int m=190;m<=192;++m)
            for(int i=0;i<=m-n;++i)output.WriteLine("SPLIT "+m+" "+i+" "+placements[m,i]);
        output.WriteLine("TOTAL "+directed+" "+retained);output.Close();
    }
}
