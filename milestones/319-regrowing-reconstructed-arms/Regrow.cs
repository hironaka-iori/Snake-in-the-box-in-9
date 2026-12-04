using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

class Regrow {
    static int n,space,floor,goal,limit,sourceId;
    static bool saturated,record;
    static Dictionary<string,int> store=new Dictionary<string,int>();
    static List<string> paths=new List<string>();
    static StreamWriter output;
    static long pivots,extensions,trims,states;
    static int[] at,ball,labels,indexOf;
    static char[] fwd,rev;
    static int[][] swap;
    static void Normal(int[] p,int count,bool reverse,char[] dst){
        for(int b=0;b<n;b++)labels[b]=-1;int next=0;
        for(int i=0;i<count-1;i++){int j=reverse?count-2-i:i;
            int b=indexOf[p[j]^p[j+1]];if(labels[b]<0)labels[b]=next++;
            dst[i]=(char)('a'+labels[b]);
        }
    }
    static void Add(int[] p,int count,string how){
        if(record||saturated)return;
        Normal(p,count,false,fwd);Normal(p,count,true,rev);bool smaller=false;
        for(int i=0;i<count-1;i++)if(fwd[i]!=rev[i]){smaller=rev[i]<fwd[i];break;}
        string key=new string(smaller?rev:fwd,0,count-1);if(store.ContainsKey(key))return;
        if(paths.Count>=limit){saturated=true;return;}
        store.Add(key,paths.Count);paths.Add(key);output.WriteLine(sourceId+" "+how+" "+key);
        if(count-1>=goal){output.Flush();record=true;}
    }
    static void Visit(string key){
        int m=key.Length;int[] p=new int[m+1],q=new int[m+2];
        for(int i=0;i<m;i++)p[i+1]=p[i]^(1<<(key[i]-'a'));
        Array.Clear(ball,0,space);
        for(int v=0;v<space;v++)at[v]=-1;
        for(int i=0;i<=m;i++){int v=p[i];at[v]=i;ball[v]++;
            for(int j=0;j<n;j++)ball[v^(1<<j)]++;}
        for(int k=0;k<2;k++){
            int tip=k==0?p[0]:p[m];
            Array.Copy(p,0,q,k==0?1:0,m+1);
            for(int b=0;b<n;b++){int v=tip^(1<<b);if(ball[v]!=1)continue;
                q[k==0?0:m+1]=v;extensions++;Add(q,m+2,"e"+k+","+b);}
            if(m>floor){Array.Copy(p,k==0?1:0,q,0,m);trims++;Add(q,m,"t"+k);}
        }
        int[] ranges=new int[m+2];
        for(int h=0;h<swap.Length;h++){
            int[] map=swap[h];if(map==null)continue;
            int first=m,last=-1;
            for(int j=0;j<m;j++)if(((p[j]^p[j+1])&h)!=0){first=Math.Min(first,j);last=j;}
            for(int phase=0;phase<2;phase++){
                int t=phase*h;Array.Clear(ranges,0,m+2);
                for(int j=1;j<=m;j++){
                    int v=map[p[j]]^t,a=at[v];int earliest=(a<0?m+1:a);
                    for(int b=0;b<n;b++){a=at[v^(1<<b)];if(a>=0&&a<earliest)earliest=a;}
                    if(earliest+2<=j){ranges[earliest]++;ranges[j]--;}
                }
                int blocked=0;
                for(int cut=0;cut<m;cut++){
                    blocked+=ranges[cut];
                    if(cut<=first||cut>last||blocked!=0||(map[p[cut]]^t)!=p[cut])continue;
                    pivots++;Array.Copy(p,0,q,0,cut+1);
                    for(int i=cut+1;i<=m;i++)q[i]=map[p[i]]^t;
                    Add(q,m+1,"p"+cut+","+h);
                }
            }
        }
    }
    public static void Main(string[] args){
        n=int.Parse(args[2]);space=1<<n;floor=int.Parse(args[3]);goal=int.Parse(args[4]);limit=int.Parse(args[5]);
        labels=new int[n];at=new int[space];ball=new int[space];indexOf=new int[space];
        fwd=new char[space];rev=new char[space];swap=new int[space][];
        for(int a=0;a<n;a++){indexOf[1<<a]=a;
            for(int b=a+1;b<n;b++){int t=(1<<a)|(1<<b);swap[t]=new int[space];
                for(int x=0;x<space;x++)swap[t][x]=(((x>>a)^(x>>b))&1)!=0?x^t:x;}}
        using(output=new StreamWriter(args[1])){
            sourceId=-1;
            foreach(var line in File.ReadLines(args[0])){
                var p=Array.ConvertAll(line.Split(','),int.Parse);if(p.Length-1>=floor)Add(p,p.Length,"seed");
            }
            for(sourceId=0;sourceId<paths.Count&&!saturated&&!record;sourceId++){Visit(paths[sourceId]);states++;}
            Console.WriteLine(paths.Count+" "+states+" "+pivots+" "+extensions+" "+trims+" "+saturated+" "+record);
        }
    }
}
