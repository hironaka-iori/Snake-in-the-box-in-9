using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

partial class Lifts {
    static readonly int[] weights=new int[512];
    static int[] path,head,colour,component,parent,queue,choices,arcTo,arcSign,arcNext;
    static int used,minusA,minusB,vertices,hidden,threshold,minimum;
    static bool excludeStars;
    static long selected,charts,pure,withCorner,cornerAttempts;
    static List<int> obstruction=new List<int>();
    static StreamWriter constructions,totals;

    static void Arc(int a,int b,int s){
        arcTo[used]=b;arcSign[used]=s;arcNext[used]=head[a];head[a]=used++;
    }
    static void AddWitness(int v) {
        if(!obstruction.Contains(v))obstruction.Add(v);
    }
    static bool Paint(int omit,bool explain) {
        for(int i=0;i<vertices;i++)colour[i]=-1;
        for(int start=0;start<vertices;start++)if(start!=omit&&colour[start]<0) {
            int read=0,count=1;queue[0]=start;colour[start]=0;component[start]=start;parent[start]=-1;
            while(read<count) {
                int a=queue[read++];
                for(int arc=head[a];arc>=0;arc=arcNext[arc]) {
                    int b=arcTo[arc];if(b==omit)continue;
                    int value=colour[a]^arcSign[arc];
                    if(colour[b]<0){
                        colour[b]=value;component[b]=start;parent[b]=a;queue[count++]=b;
                    }else if(colour[b]!=value){
                        if(explain){
                            for(int x=a;x>=0;x=parent[x])AddWitness(x);
                            for(int x=b;x>=0;x=parent[x])AddWitness(x);
                        }
                        return false;
                    }
                }
            }
        }
        return true;
    }
    static bool LegalAt(int i,int j,int distance) {
        return Math.Abs(i-j)==1?distance==1:distance>1;
    }
    static bool FreeVertex(int hole,int replacement) {
        for(int i=0;i<vertices;i++)choices[i]=-1;
        for(int i=0;i<vertices;i++)if(i!=hole) {
            int delta=path[i]^replacement;
            bool a=LegalAt(i,hole,weights[delta]),b=LegalAt(i,hole,weights[delta^hidden]);
            if(!a&&!b)return false;
            if(a&&b)continue;
            int c=component[i],needed=colour[i]^(a?0:1);
            if(choices[c]>=0 && choices[c]!=needed)return false;
            choices[c]=needed;
        }
        return true;
    }
    static void Emit(int hole,int replacement) {
        var result=new int[vertices];
        for(int i=0;i<vertices;i++) {
            int value=hole<0?0:Math.Max(0,choices[component[i]]);
            result[i]=i==hole?replacement:path[i]^((colour[i]^value)==0?0:hidden);
        }
        constructions.WriteLine("{0} {1} {2} {3} {4} {5} {6}",qid,bit,lo,hi,hidden,hole,String.Join(",",result));
        constructions.Flush();
    }
    static void Solve() {
        obstruction.Clear();used=0;minusA=minusB=-1;
        for(int i=0;i<vertices;i++)head[i]=-1;
        for(int i=0;i<vertices;i++)for(int j=0;j<i;j++) {
            int delta=path[i]^path[j];
            bool same=LegalAt(i,j,weights[delta]),diff=LegalAt(i,j,weights[delta^hidden]);
            if(same&&diff)continue;
            if(!same&&!diff) {
                if(minusA<0){minusA=i;minusB=j;AddWitness(i);AddWitness(j);}
                else {
                    for(int k=obstruction.Count-1;k>=0;k--)if(obstruction[k]!=i&&obstruction[k]!=j)obstruction.RemoveAt(k);
                    if(obstruction.Count==0)return;
                }
            }else {int s=same?0:1;Arc(i,j,s);Arc(j,i,s);}
        }
        if(minusA<0&&Paint(-1,true)){pure++;Emit(-1,0);return;}
        foreach(int hole in obstruction) {
            cornerAttempts++;
            if(!Paint(hole,false))continue;
            int anchor=hole==0?1:hole-1;
            for(int a=0;a<dim;a++)for(int flip=0;flip<2;flip++){
                int v=path[anchor]^(1<<a)^(flip==0?0:hidden);
                if(FreeVertex(hole,v)){withCorner++;Emit(hole,v);return;}
            }
        }
    }
    static bool IsStar(int m) {
        if(lo==hi){
            if(lo>0&&lo+1<n)return false;
            for(int i=0;i<n;i++)if(i!=lo && weights[q[i]^q[lo]^bit]<=1)return false;
            return true;
        }
        bool lengthOne=hi==lo+1;
        if(m==0)return lengthOne;
        if(m>dim+1)return false;
        int sk=Sum(1),sh=Sum(3);
        if(!lengthOne && (long)m*Sum(2)==(long)sk*sk)return true;
        return (long)m*Sum(4)==(long)sh*sh && (!lengthOne||sh==m*lo||sh==m*hi);
    }
    static bool Wanted() {
        int m=lo==hi?0:Sum(0);
        if(threshold<0)return IsStar(m);
        int defects=m+(hi==lo+1?1:0);
        if(lo==hi){
            // Duplicated ports, incidences at their old neighbours, and conflicts at the middle copy.
            defects=1+(lo>0?1:0)+(lo+1<n?1:0);
            for(int i=0;i<n;i++)if(i!=lo&&weights[q[i]^q[lo]^bit]<=1)defects++;
        }
        return defects>=minimum&&defects<=threshold&&(!excludeStars||!IsStar(m));
    }
    static void Allocate(int k) {
        vertices=k;head=new int[k];colour=new int[k];component=new int[k];parent=new int[k];
        queue=new int[k];choices=new int[k];int count=k*k;arcTo=new int[count];arcSign=new int[count];arcNext=new int[count];
    }
    public static void CopiesMain(string[] args) {
        for(int i=1;i<512;i++)weights[i]=weights[i>>1]+(i&1);
        dim=int.Parse(args[1]);threshold=int.Parse(args[4]);bool control=args[5]=="control";
        minimum=int.Parse(args[6]);excludeStars=args[7]=="1";
        using(constructions=new StreamWriter(args[2]))using(totals=new StreamWriter(args[3])) {
            foreach(string line in File.ReadLines(args[0])) {
                q=Array.ConvertAll(line.Split(','),int.Parse);n=q.Length;stride=n+1;
                Allocate(n+2);selected=charts=pure=withCorner=cornerAttempts=0;
                for(int t=0;t<5;t++)ps[t]=new int[stride*stride];
                for(int v=0;v<index.Length;v++)index[v]=-1;
                for(int i=0;i<n;i++)index[q[i]]=i;
                for(int e=0;e<dim;e++){
                    bit=1<<e;Tables();
                    for(lo=0;lo<n;lo++)for(hi=lo;hi<n;hi++){
                        if(control ? (e!=7||lo!=0||(hi!=1&&hi!=n-1)) : !Wanted())continue;
                        selected++;path=Make();
                        for(int a=0;a<dim;a++)for(int b=a+1;b<dim;b++){
                            if(control && (a!=6||b!=7))continue;
                            hidden=(1<<a)|(1<<b);charts++;Solve();
                        }
                    }
                }
                totals.WriteLine("{0} {1} {2} {3} {4} {5}",qid,selected,charts,pure,withCorner,cornerAttempts);
                totals.Flush();qid++;
            }
        }
    }
}
class CopiesRoot {public static void Main(string[] args){Lifts.CopiesMain(args);}}
