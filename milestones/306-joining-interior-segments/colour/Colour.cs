using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

// Colour the antipodal pairs of the three omitted coordinates. Equality
// classes are contracted before any search for the four colours.
class Colour {
    const int Max=260;
    static readonly int[] parent=new int[Max],baseSite=new int[Max],side=new int[Max],head=new int[128],link=new int[Max];
    static readonly int[] positionClass=new int[Max],rootClass=new int[Max],col=new int[Max],used=new int[Max],degree=new int[Max];
    static readonly int[,] neighbours=new int[Max,Max],seenEdge=new int[Max,Max];
    static readonly int[] pop=new int[512],edgeI=new int[Max*(Max-1)/2],edgeJ=new int[Max*(Max-1)/2];
    static int n,baseDim,size,count,classes,edges,stamp,limit,calls,axes,source,at,other,axis;
    static int[] bankPath;
    static long tries,loops,failed,unknown,success,nodes;
    static bool exhausted,stop;
    static string mode;
    static StreamWriter output;
    static int Find(int x) {
        while(parent[x]!=x){parent[x]=parent[parent[x]];x=parent[x];}return x;
    }
    static void Equal(int i,int j){parent[Find(i)]=Find(j);}
    static void Different(int i,int j){edgeI[edges]=i;edgeJ[edges++]=j;}
    static bool Build(){
        edges=0;classes=0;++stamp;
        for(int i=0;i<size;i++)head[i]=-1;
        for(int i=0;i<count;i++){
            parent[i]=i;rootClass[i]=-1;
            int b=baseSite[i];side[i]=(pop[b]+i)&1;
            for(int j=head[b];j>=0;j=link[j]){
                if(side[i]==side[j] || i==j+1)Different(i,j);
                else Equal(i,j);
            }
            for(int a=0;a<baseDim;a++)
                for(int j=head[b^(1<<a)];j>=0;j=link[j]){
                    if(i==j+1)Equal(i,j);
                    else if(side[i]==side[j])Different(i,j);
                }
            link[i]=head[b];head[b]=i;
        }
        for(int i=0;i<count;i++){
            int root=Find(i);
            if(rootClass[root]<0){rootClass[root]=classes;col[classes]=-1;used[classes]=0;degree[classes++]=0;}
            positionClass[i]=rootClass[root];
        }
        for(int e=0;e<edges;e++){
            int u=positionClass[edgeI[e]],v=positionClass[edgeJ[e]];
            if(u==v)return false;
            if(seenEdge[u,v]==stamp)continue;
            seenEdge[u,v]=seenEdge[v,u]=stamp;
            neighbours[u,degree[u]++]=v;neighbours[v,degree[v]++]=u;
        }
        return true;
    }
    static readonly int[,] saved=new int[Max,Max];
    static bool Paint(int depth,int colours){
        if(depth==classes)return true;
        if(++calls>limit){exhausted=true;return false;}
        int best=-1,score=-1;
        for(int v=0;v<classes;v++)if(col[v]<0){
            int s=pop[used[v]]*Max+degree[v];
            if(s>score){best=v;score=s;}
        }
        for(int c=0;c<Math.Min(4,colours+1);c++){
            int bit=1<<c;if((used[best]&bit)!=0)continue;
            col[best]=c;bool viable=true;
            for(int k=0;k<degree[best];k++){
                int v=neighbours[best,k];saved[depth,k]=used[v];
                used[v]|=bit;if(col[v]<0 && used[v]==15)viable=false;
            }
            if(viable && Paint(depth+1,Math.Max(colours,c+1)))return true;
            for(int k=0;k<degree[best];k++)used[neighbours[best,k]]=saved[depth,k];
            col[best]=-1;if(exhausted)return false;
        }
        return false;
    }
    static int Inflate(int b,int inner){
        int v=0,k=0,l=0;for(int a=0;a<n;a++){
            int bit=(axes&(1<<a))==0?(b>>k++)&1:(inner>>l++)&1;
            v|=bit<<a;
        }return v;
    }
    static void Solve(){
        ++tries;if(!Build()){++loops;return;}
        calls=0;exhausted=false;bool solved=Paint(0,0);nodes+=calls;
        if(!solved){if(exhausted)++unknown;else ++failed;return;}
        ++success;int[] even={0,3,5,6};int[] q=new int[count];
        for(int i=0;i<count;i++)q[i]=Inflate(baseSite[i],even[col[positionClass[i]]]^(side[i]*7));
        output.WriteLine("PATH "+source+" "+axes+" "+at+" "+other+" "+axis+" "+String.Join(",",q));output.Flush();
        if(mode!="baseline")stop=true;
    }
    static void RunChart(int[] trace,int direction){
        int step=direction<0?0:1<<direction;axis=direction;other=-1;
        if(mode=="baseline"){
            Array.Copy(trace,baseSite,trace.Length);count=trace.Length;at=-1;Solve();return;
        }
        if(mode=="two"){
            count=trace.Length+2;
            for(at=0;at<trace.Length && !stop;at++)
                for(other=at;other<trace.Length && !stop;other++){
                    // Insert one private move after each of these two source vertices.
                    int h=0;for(int j=0;j<trace.Length;j++){
                        baseSite[h++]=trace[j];if(j==at)baseSite[h++]=trace[j];if(j==other)baseSite[h++]=trace[j];
                    }Solve();
                }
            return;
        }
        count=trace.Length+1;
        for(at=0;at<trace.Length && !stop;at++){
            if(mode=="end" && at!=0 && at!=trace.Length-1)continue;
            Array.Copy(trace,baseSite,at+1);
            for(int j=at;j<trace.Length;j++)baseSite[j+1]=trace[j]^step;
            Solve();
        }
    }
    static void Main(string[] args){
        n=int.Parse(args[1]);baseDim=n-3;size=1<<baseDim;limit=int.Parse(args[2]);mode=args[3];
        int start=int.Parse(args[4]),end=int.Parse(args[5]),first=int.Parse(args[6]),last=int.Parse(args[7]);
        for(int i=1;i<pop.Length;i++)pop[i]=pop[i>>1]+(i&1);
        var donors=File.ReadAllLines(args[0]);
        using(output=new StreamWriter(args[8])){
            for(source=start;source<end && !stop;source++){
                bankPath=Array.ConvertAll(donors[source].Split(','),int.Parse);
                tries=loops=failed=unknown=success=nodes=0;int charts=0;
                for(axes=first;axes<=last && !stop;axes++){
                    if(pop[axes]!=3)continue;
                    int[] trace=new int[bankPath.Length];
                    for(int i=0;i<trace.Length;i++){
                        int h=0;for(int a=0;a<n;a++)if((axes&(1<<a))==0)trace[i]|=((bankPath[i]>>a)&1)<<h++;
                    }
                    for(int d=-1;d<(mode=="all"?baseDim:0) && !stop;d++)RunChart(trace,d);
                    ++charts;
                }
                output.WriteLine("ROW "+source+" "+charts+" "+tries+" "+loops+" "+failed+" "+unknown+" "+success+" "+nodes);output.Flush();
            }
        }
    }
}
