using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

// No vertex outside the proposed 97-set can be an endpoint at length 192.
class MajorityPairs {
    static int[] bits=new int[512],degree=new int[512],labelOne=new int[512];
    static bool[] selected=new bool[512],emptyLabel=new bool[512];
    static int[] firstSite,secondSite,firstLabel,secondLabel;
    static int[][] affected,singles,empty;
    static int[] changes=new int[512],stamp=new int[512],changed=new int[64],edgeStamp;
    static int step,usedCount,baseLeaves;
    static bool Adj(int a,int b){int z=a^b;return z!=0&&(z&(z-1))==0;}
    static void Delta(int v,int d){
        if(stamp[v]!=step){stamp[v]=step;changes[v]=0;changed[usedCount++]=v;}
        changes[v]+=d;
    }
    static void EdgesLost(int x,int y){
        foreach(int e in affected[x]){
            if(edgeStamp[e]==step)continue;
            edgeStamp[e]=step;
            int a=firstLabel[e],b=secondLabel[e];
            if((Adj(a,x)||Adj(a,y))&&(b<0||Adj(b,x)||Adj(b,y))){
                Delta(firstSite[e],-1);Delta(secondSite[e],-1);
            }
        }
    }
    static int[] reached=new int[512];
    static int Connect(int x,int y,int tag){
        int result=0;
        foreach(int w in singles[x]){
            if(Adj(w,y))continue;
            int v=labelOne[w];
            if(reached[v]==tag)continue;
            reached[v]=tag;Delta(v,1);++result;
        }
        return result;
    }
    static void Setup(int[] support){
        Array.Clear(selected,0,512);Array.Clear(degree,0,512);Array.Clear(emptyLabel,0,512);
        for(int n=0;n<512;n++)labelOne[n]=-1;
        foreach(int v in support)selected[v]=true;
        var ends=new Dictionary<int,List<int>>();
        foreach(int z in Enumerable.Range(0,512))if((bits[z]&1)!=(bits[support[0]]&1)){
            int u=-1,v=-1,n=0;
            for(int a=0;a<9;a++)if(selected[z^(1<<a)]){
                int s=z^(1<<a);if(n==0)u=s;else if(n==1)v=s;n++;
            }
            if(n==0)emptyLabel[z]=true;
            if(n==1)labelOne[z]=u;
            if(n==2){
                int key=Math.Min(u,v)*512+Math.Max(u,v);
                if(!ends.ContainsKey(key))ends.Add(key,new List<int>());
                ends[key].Add(z);
            }
        }
        int length=ends.Count;
        firstSite=new int[length];secondSite=new int[length];firstLabel=new int[length];secondLabel=new int[length];
        edgeStamp=new int[length];var incident=new int[512];for(int i=0;i<512;i++)incident[i]=-1;
        int j=0;
        foreach(var row in ends.OrderBy(e=>e.Key)){
            int a=row.Key/512,b=row.Key%512;
            firstSite[j]=a;secondSite[j]=b;degree[a]++;degree[b]++;
            firstLabel[j]=row.Value[0];secondLabel[j]=row.Value.Count==2?row.Value[1]:-1;
            foreach(int w in row.Value)incident[w]=j;j++;
        }
        if(support.Any(v=>degree[v]<1))throw new InvalidDataException("Original support is not spanned");
        baseLeaves=support.Count(v=>degree[v]==1);
        affected=new int[512][];singles=new int[512][];empty=new int[512][];
        for(int x=0;x<512;x++)if(!selected[x]&&(bits[x]&1)==(bits[support[0]]&1)){
            int[] adj=Enumerable.Range(0,9).Select(a=>x^(1<<a)).ToArray();
            affected[x]=adj.Where(w=>incident[w]>=0).Select(w=>incident[w]).Distinct().ToArray();
            singles[x]=adj.Where(w=>labelOne[w]>=0).ToArray();
            empty[x]=adj.Where(w=>emptyLabel[w]).ToArray();
        }
    }
    static int Filter(int x,int y){
        if(singles[x].Length==0&&singles[y].Length==0)return 0;
        bool mutual=false;
        if(bits[x^y]==2)foreach(int z in empty[x])if(Adj(z,y)){mutual=true;break;}
        if(!mutual&&(singles[x].Length==0||singles[y].Length==0))return 1;
        ++step;usedCount=0;
        EdgesLost(x,y);EdgesLost(y,x);
        int dx=Connect(x,y,2*step),dy=Connect(y,x,2*step+1);
        if(dx+dy==0)return 0;
        if(mutual){dx++;dy++;}
        if(dx==0||dy==0)return 1;
        int leaves=baseLeaves+(dx==1?1:0)+(dy==1?1:0);
        for(int k=0;k<usedCount;k++){
            int v=changed[k],n=degree[v]+changes[v];
            if(n==0)return 2;
            leaves+=(n==1?1:0)-(degree[v]==1?1:0);
        }
        return leaves>2?3:4;
    }
    static void Main(string[] args){
        for(int v=1;v<512;v++)bits[v]=bits[v>>1]+(v&1);
        int id=0;
        foreach(string line in File.ReadLines(args[0])){
            int[] support=Array.ConvertAll(line.Split(','),int.Parse);Setup(support);
            int[] outs=Enumerable.Range(0,512).Where(v=>affected[v]!=null).ToArray();int[] c=new int[5];
            for(int n=1;n<outs.Length;n++)for(int m=0;m<n;m++){
                int x=outs[m],y=outs[n],code=Filter(x,y);c[code]++;
                if(code==4)Console.WriteLine("C "+id+" "+x+" "+y);
            }
            Console.WriteLine("F "+id+" "+string.Join(" ",c));
            id++;
        }
    }
}
