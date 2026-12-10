using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

// Independent enumeration: anchor an original far-donor endpoint, map all
// coordinates and recover the bridge endpoint and the third port by inverse lookup.
class EndpointReplay {
    static List<byte[]> direct=new List<byte[]>(),inverse=new List<byte[]>();
    static int[] best={-1,-1};static string[] winner=new string[2];
    static long maps,bridges,portOrders;
    class Entry {public int X,Y;public int[] Permutations;}
    class Source {public int Id;public bool Reverse;public int[] Path,Positions;}
    static int[] Parse(string s){return s.Split(',').Select(int.Parse).ToArray();}
    static void Generate(int k,int free,int[] mapping){
        if(k<8){
            for(int j=0;j<8;j++)if((free&(1<<j))!=0){
                mapping[k]=1<<j;Generate(k+1,free^(1<<j),mapping);
            }
            return;
        }
        byte[] table=new byte[256],back=new byte[256];
        for(int b=0;b<8;b++)for(int x=0;x<(1<<b);x++)table[x+(1<<b)]=(byte)(table[x]+mapping[b]);
        for(int x=0;x<256;x++)back[table[x]]=(byte)x;
        direct.Add(table);inverse.Add(back);
    }
    static IEnumerable<int> Range(int a,int b){
        int sign=a<=b?1:-1;for(int i=a;;i+=sign){yield return i;if(i==b)break;}
    }
    static void Record(int kind,int chart,int donor,bool reverse,int[] p,int[] main,int[] ret,
                       int rank,int tr,bool flipped,int j,int k,int end){
        int edges=main.Length+ret.Length+j+Math.Abs(k-end)+1;
        if(edges<=best[kind])return;
        best[kind]=edges;byte[] lut=direct[rank];var q=new List<int>(main);
        q.AddRange(Range(flipped?j:0,flipped?0:j).Select(i=>256+(lut[p[i]]^tr)));
        q.AddRange(ret);
        q.AddRange(Range(k,end).Select(i=>256+(lut[p[i]]^tr)));
        if(q.Count!=edges+1)throw new Exception("edge count");
        int m=p.Length;int[] indices={flipped?j:0,flipped?0:j,k,end};
        if(reverse)indices=indices.Select(t=>m-1-t).ToArray();
        int[] axis=Enumerable.Range(0,8).Select(b=>Array.IndexOf(new int[]{1,2,4,8,16,32,64,128},(int)lut[1<<b])).ToArray();
        winner[kind]=string.Join(" ",new[]{kind,edges,chart,donor,tr})+" "+string.Join(",",indices)+" "+
                     string.Join(",",axis)+" "+string.Join(",",q);
    }
    static Entry[] Buckets(int dx,int dy){
        var groups=new Dictionary<int,List<int>>();
        for(int i=0;i<inverse.Count;i++){
            int key=inverse[i][dx]+256*inverse[i][dy];List<int> values;
            if(!groups.TryGetValue(key,out values)){values=new List<int>();groups[key]=values;}
            values.Add(i);
        }
        return groups.Select(g=>new Entry{X=g.Key&255,Y=g.Key>>8,Permutations=g.Value.ToArray()}).ToArray();
    }
    static void Scan(int chart,Source source,int[] main,int[] ret,bool flipped,bool[] used,Entry[] groups){
        int[] p=source.Path,pos=source.Positions;int m=p.Length,x0=p[0];
        int anchor=flipped?ret[0]:main[main.Length-1];maps+=direct.Count;
        foreach(var group in groups){
            int j=pos[x0^group.X],k=pos[x0^group.Y];
            if(j<1 || j>m-3 || k<j+2)continue;
            portOrders+=group.Permutations.Length;
            foreach(int i in group.Permutations){
            byte[] lut=direct[i];int tr=anchor^lut[x0];
            bool clear=true;
            for(int b=1;b<j;b++)if(used[tr^lut[p[b]]]){clear=false;break;}
            if(!clear)continue;
            bridges++;
            int end=k,limit=k==m-1?j+2:m-1,step=limit<k?-1:1;
            while(end!=limit && !used[tr^lut[p[end+step]]])end+=step;
            // At the outer endpoint, stopping earlier enlarges the interior gap.
            bool complete=k==m-1 || end==limit;
            if(complete)Record(0,chart,source.Id,source.Reverse,p,main,ret,i,tr,flipped,j,k,end);
            Record(1,chart,source.Id,source.Reverse,p,main,ret,i,tr,flipped,j,k,end);
            }
        }
    }
    static void Main(string[] args){
        Generate(0,255,new int[8]);if(direct.Count!=40320)throw new Exception("coordinate count");
        var far=File.ReadAllLines(args[1]).Select(Parse).ToArray();int id=0;
        var sources=new List<Source>();
        for(int n=0;n<far.Length;n++)foreach(bool reverse in new[]{false,true}){
            int[] p=reverse?far[n].Reverse().ToArray():far[n];
            int[] pos=Enumerable.Repeat(-1,256).ToArray();for(int i=0;i<p.Length;i++)pos[p[i]]=i;
            sources.Add(new Source{Id=n,Reverse=reverse,Path=p,Positions=pos});
        }
        foreach(string row in File.ReadLines(args[0])){
            string[] sides=row.Split(' ');
            int[] a=Parse(sides[0]),r=Parse(sides[1]);bool[] used=new bool[256];
            foreach(int x in a.Concat(r))used[x]=true;
            foreach(int[] main in new[]{a,a.Reverse().ToArray()})
                foreach(int[] ret in new[]{r,r.Reverse().ToArray()})
                    foreach(bool flipped in new[]{false,true}){
                        int tip=main[main.Length-1],near=ret[0],farTip=ret[ret.Length-1];
                        var buckets=Buckets(tip^near,(flipped?near:tip)^farTip);
                        foreach(var source in sources)Scan(id,source,main,ret,flipped,used,buckets);
                    }
            id++;
        }
        File.WriteAllLines(args[2],new[]{maps+" "+portOrders+" "+bridges}.Concat(winner.Where(s=>s!=null)));
    }
}
