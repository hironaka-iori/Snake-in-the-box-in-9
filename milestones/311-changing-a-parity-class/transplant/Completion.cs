using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

// Contract the interior of each compulsory path. Branch only on exterior
// vertices still compatible with the compulsory interiors.
class Completion {
    static int[][] near;
    static int[] cube,colour;
    static int hidden,hiddenEven,target,limit; static long states;
    static int[] witness;
    static int Parity(int x){int r=0;while(x!=0){r^=1;x&=x-1;}return r;}
    static bool Propagate(byte[] a,out int choice){
        choice=-1;
        bool changed=true;
        int n=a.Length;
        int[] fixedDegree=new int[n],possibleDegree=new int[n],queue=new int[n];
        while(changed){
            changed=false;
            int available=hidden,even=hiddenEven,ends=0,start=-1;
            for(int v=0;v<n;v++)if(a[v]!=0){
                available++;even+=1-colour[v];int d=0,p=0;
                foreach(int u in near[v]){if(a[u]>0)p++;if(a[u]==2)d++;}
                possibleDegree[v]=p;fixedDegree[v]=d;
                if(a[v]==2){
                    start=v;
                    if(d>2 || p==0)return false;
                    if(p==1)ends++;
                }
            }
            int odd=available-even,half=target/2;
            if(ends>2 || available<target || Math.Min(even,odd)<half)return false;
            for(int v=0;v<n;v++)if(a[v]!=0){
                int d=fixedDegree[v],p=possibleDegree[v];
                if(a[v]==2){
                    bool all=d==2,need=p==1 || ends==2 && p==2;
                    foreach(int u in near[v])if(a[u]==1){
                        if(all){a[u]=0;changed=true;}
                        else if(need){a[u]=2;changed=true;}
                    }
                }else if(d>2 || p==0 || ends==2 && p==1){
                    a[v]=0;changed=true;
                }else if(available==target || (colour[v]==0?even:odd)==half){
                    a[v]=2;changed=true;
                }
                // The current degrees were computed together. Refresh them
                // before drawing implications from newly fixed neighbours.
                if(changed)break;
            }
            if(changed)continue;
            bool[] reached=new bool[n];
            int lo=0,hi=0;queue[hi++]=start;reached[start]=true;
            while(lo<hi){int v=queue[lo++];foreach(int u in near[v])if(a[u]>0&&!reached[u]){reached[u]=true;queue[hi++]=u;}}
            for(int v=0;v<n;v++)if(a[v]>0&&!reached[v]){
                if(a[v]==2)return false;
                a[v]=0;changed=true;
            }
            if(changed)continue;
            Array.Clear(reached,0,n);
            for(int v=0;v<n;v++)if(a[v]==2&&!reached[v]){
                lo=hi=0;queue[hi++]=v;reached[v]=true;int endsInComponent=0;
                while(lo<hi){int x=queue[lo++];if(fixedDegree[x]<2)endsInComponent++;
                    foreach(int u in near[x])if(a[u]==2&&!reached[u]){reached[u]=true;queue[hi++]=u;}}
                if(endsInComponent==0)return false;
            }
            int score=-1;
            for(int v=0;v<n;v++)if(a[v]==1){
                int weight=3*possibleDegree[v]+5*fixedDegree[v];
                foreach(int u in near[v])if(a[u]==2)weight+=possibleDegree[u];
                if(weight>score){score=weight;choice=v;}
            }
        }
        return true;
    }
    static int Explore(byte[] a){
        if(++states>limit)return -1;
        int v;if(!Propagate(a,out v))return 0;
        if(v<0){
            var selected=new List<int>();for(int j=0;j<a.Length;j++)if(a[j]==2)selected.Add(cube[j]);
            witness=selected.ToArray();return 1;
        }
        byte[] branch=(byte[])a.Clone();branch[v]=2;
        int left=Explore(branch);if(left!=0)return left;
        a[v]=0;return Explore(a);
    }
    static int Solve(int[][] parts){
        var full=new HashSet<int>(parts.SelectMany(p=>p));
        var ends=new HashSet<int>(parts.SelectMany(p=>new int[]{p.First(),p.Last()}));
        var vertices=new List<int>(ends.OrderBy(x=>x));
        hidden=full.Count-ends.Count;hiddenEven=full.Count(x=>!ends.Contains(x)&&Parity(x)==0);
        for(int v=32;v<512;v++)if(!full.Contains(v)){
            int degree=0;bool good=true;
            for(int i=0;i<9;i++){int u=v^(1<<i);if(full.Contains(u)){if(!ends.Contains(u)||++degree>2){good=false;break;}}}
            if(good)vertices.Add(v);
        }
        cube=vertices.ToArray();colour=cube.Select(Parity).ToArray();
        var id=new Dictionary<int,int>();for(int i=0;i<cube.Length;i++)id[cube[i]]=i;
        var g=new HashSet<int>[cube.Length];for(int i=0;i<cube.Length;i++)g[i]=new HashSet<int>();
        for(int i=0;i<cube.Length;i++)for(int k=0;k<9;k++){
            int j;if(id.TryGetValue(cube[i]^(1<<k),out j))g[i].Add(j);
        }
        foreach(var p in parts)if(p.Length>1){int i=id[p.First()],j=id[p.Last()];g[i].Add(j);g[j].Add(i);}
        near=g.Select(row=>row.ToArray()).ToArray();
        byte[] a=cube.Select(v=>ends.Contains(v)?(byte)2:(byte)1).ToArray();
        states=0;witness=null;return Explore(a);
    }
    static void Main(string[] args){
        target=int.Parse(args[1])+1;limit=int.Parse(args[2]);
        using(var w=new StreamWriter(args[3])){
            int i=0;foreach(var row in File.ReadLines(args[0])){
                var parts=row.Split('|').Select(p=>Array.ConvertAll(p.Split(','),int.Parse)).ToArray();
                int result=Solve(parts);w.WriteLine(i+" "+result+" "+states+" "+(witness==null?"-":String.Join(",",witness)));w.Flush();i++;
            }
        }
    }
}
