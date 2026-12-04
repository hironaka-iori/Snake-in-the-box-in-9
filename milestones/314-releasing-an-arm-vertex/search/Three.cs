using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

class Three {
    static int n,size,target,id,lo,hi,shift,gap,cap;
    static int[] donor,at,port=new int[6],contacts,blocked,queue,seen,degree,sole;
    static int[][] touch,inside;
    static int[] lengths=new int[3];
    static bool[] retained;
    static long candidates,clean,reachable,nodes,solutions,capped;
    static int best=-1,stamp,visits;
    static bool halt,limited;
    static StreamWriter output;
    static bool Adj(int x,int y){int z=x^y;return z!=0&&(z&(z-1))==0;}
    static void Fill(int v){retained[v]=true;for(int b=0;b<n;b++)contacts[v^(1<<b)]++;}
    static bool Allowed(int v,int s,int t,bool first){
        if(retained[v])return false;
        return contacts[v]==(first?1:0)+(Adj(v,t)?1:0);
    }
    static bool Reach(int side){
        int s=port[2*side],t=port[2*side+1];stamp++;seen[s]=stamp;queue[0]=s;int end=1;
        for(int h=0;h<end;h++){int u=queue[h];
            for(int b=0;b<n;b++){int v=u^(1<<b);if(seen[v]==stamp||!Allowed(v,s,t,u==s))continue;
                if(Adj(v,t))return true;seen[v]=stamp;queue[end++]=v;}
        }return false;
    }
    static void Report(){
        solutions++;int edges=donor.Length-3+lengths.Sum();
        if(edges<=best)return;best=edges;var p=new List<int>();
        for(int i=0;i<donor.Length;i++){
            if(i==gap){p.AddRange(inside[2].Take(lengths[2]-1));continue;}
            p.Add(donor[i]);
            if(i!=lo)continue;
            p.AddRange(inside[0].Take(lengths[0]-1));
            for(int j=lo;j<=hi;j++)p.Add(donor[j]^shift);
            p.AddRange(inside[1].Take(lengths[1]-1));i=hi-1;
        }
        output.WriteLine("W "+id+" "+lo+" "+hi+" "+shift+" "+gap+" "+string.Join(",",lengths)+" "+string.Join(",",p));output.Flush();
        if(edges>=target)halt=true;
    }
    static void Visit(int stage,int u,int count){
        if(limited||halt)return;if(++visits>cap){limited=true;return;}
        int side=(stage+2)%3,s=port[side*2],t=port[side*2+1];
        for(int b=0;b<n&&!limited&&!halt;b++){
            int v=u^(1<<b);if(blocked[v]!=(count==0?0:1)||!Allowed(v,s,t,count==0))continue;
            inside[side][count]=v;blocked[v]++;for(int j=0;j<n;j++)blocked[v^(1<<j)]++;
            if(Adj(v,t)){lengths[side]=count+2;
                if(stage==2)Report();else Visit(stage+1,port[((side+1)%3)*2],0);
            }else Visit(stage,v,count+1);
            blocked[v]--;for(int j=0;j<n;j++)blocked[v^(1<<j)]--;
        }
    }
    static void Arrange(){
        Array.Clear(retained,0,size);Array.Clear(contacts,0,size);
        for(int j=0;j<donor.Length;j++){
            if(j!=gap&&(j<=lo||j>=hi))Fill(donor[j]);
            if(j>=lo&&j<=hi)Fill(donor[j]^shift);
        }
        port[0]=donor[lo];port[1]=port[0]^shift;port[3]=donor[hi];port[2]=port[3]^shift;
        if(gap>=0){port[4]=donor[gap-1];port[5]=donor[gap+1];}
        }
    static void Chart(){
        clean++;Arrange();
        if(!Reach(2)||!Reach(0)||!Reach(1))return;reachable++;visits=0;limited=false;
        Visit(0,port[4],0);nodes+=visits;if(limited)capped++;
    }
    static bool[] Potential(int side){
        // Before a release can open a port, its first newly permitted step touches the old reachable region.
        int s=port[2*side],t=port[2*side+1];var possible=new bool[donor.Length];
        stamp++;seen[s]=stamp;queue[0]=s;int end=1;
        for(int h=0;h<end;h++){int u=queue[h];
            for(int b=0;b<n;b++){
                int v=u^(1<<b);if(seen[v]==stamp)continue;
                if(retained[v]){if(at[v]>=0)possible[at[v]]=true;continue;}
                bool finish=Adj(v,t);int need=(u==s?1:0)+(finish?1:0);
                if(contacts[v]==need){
                    if(finish)return null;seen[v]=stamp;queue[end++]=v;
                }else if(contacts[v]==need+1){
                    for(int j=0;j<n;j++){int index=at[v^(1<<j)];if(index>=0)possible[index]=true;}
                }
            }
        }return possible;
    }
    static long cleanBefore,possibleAfter;
    static void CleanLayout(){
        cleanBefore++;Arrange();
        var left=Potential(0);var right=Potential(1);
        for(int d=1;d+1<donor.Length&&!halt;d++){
            if((d>=lo&&d<=hi)||(left!=null&&!left[d])||(right!=null&&!right[d]))continue;
            possibleAfter++;gap=d;Chart();
        }
    }
    static void Search(string mode){
        bool interior=mode!="port";
        at=Enumerable.Repeat(-1,size).ToArray();for(int j=0;j<donor.Length;j++)at[donor[j]]=j;
        for(int x=0;x<size;x++){var c=new List<int>();if(at[x]>=0)c.Add(at[x]);
            for(int b=0;b<n;b++){int j=at[x^(1<<b)];if(j>=0)c.Add(j);}
            touch[x]=c.ToArray();degree[x]=c.Count;sole[x]=c.Count==1?c[0]:-1;
        }
        var options=new List<int>();
        for(shift=1;shift<size&&!halt;shift++){
            if(Adj(shift,0))continue;options.Clear();
            for(int i=0;i<donor.Length;i++)if(degree[donor[i]^shift]<=1)options.Add(i);
            foreach(int l in options)foreach(int h in options){
                if(h<l+2||halt)continue;lo=l;hi=h;
                int a=sole[donor[l]^shift],z=sole[donor[h]^shift];
                if(a>=0&&z>=0&&a!=z)continue;
                gap=Math.Max(a,z);if((gap<0)!=interior)continue;
                if(gap>=0&&(gap==0||gap==donor.Length-1||(l<=gap&&gap<=h)))continue;
                candidates++;bool good=true;
                for(int i=l;i<=h&&good;i++)foreach(int j in touch[donor[i]^shift]){
                    if(l<j&&j<h)continue;if(gap<0)gap=j;else if(gap!=j){good=false;break;}
                }
                if(good&&gap<0&&mode=="clean")CleanLayout();
                if(mode!="clean"&&good&&gap>0&&gap<donor.Length-1&&(gap<l||gap>h))Chart();
            }
        }
    }
    static void Main(string[] args){
        n=int.Parse(args[2]);target=int.Parse(args[3]);cap=int.Parse(args[4]);string mode=args[5];
        size=1<<n;retained=new bool[size];contacts=new int[size];blocked=new int[size];seen=new int[size];queue=new int[size];
        touch=new int[size][];degree=new int[size];sole=new int[size];inside=new[]{new int[size],new int[size],new int[size]};
        using(output=new StreamWriter(args[1]))foreach(string line in File.ReadLines(args[0])){
            donor=Array.ConvertAll(line.Split(','),int.Parse);candidates=clean=reachable=nodes=solutions=capped=cleanBefore=possibleAfter=0;Search(mode);
            output.WriteLine("S "+id+" "+candidates+" "+clean+" "+reachable+" "+nodes+" "+solutions+" "+capped+" "+cleanBefore+" "+possibleAfter);output.Flush();id++;if(halt)break;
        }
    }
}
