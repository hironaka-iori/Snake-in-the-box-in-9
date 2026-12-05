using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

// Embed one long outer arm. Rebuild the entire opposite-facet connection
// between the retained long and short native runs.
class ReturnArms {
    class Chart{
        public int[] A,R;public int P,U,V;
        public Chart(string row){
            var s=row.Split(' ');A=s[0].Split(',').Select(int.Parse).ToArray();R=s[1].Split(',').Select(int.Parse).ToArray();
            P=A.Last();U=R.First();V=R.Last();
        }
    }
    static int[] distance=new int[256],occupied=new int[256],route;
    static bool[] banned=new bool[256];
    static int goal,steps,cap,nodes;static bool capped;
    static bool Next(int[] p){
        int i=p.Length-2;while(i>=0 && p[i]>=p[i+1])i--;if(i<0)return false;
        int j=p.Length-1;while(p[j]<=p[i])j--;int t=p[i];p[i]=p[j];p[j]=t;
        Array.Reverse(p,i+1,p.Length-i-1);return true;
    }
    static void Cover(int v,int n){
        occupied[v]+=n;for(int k=0;k<8;k++)occupied[v^(1<<k)]+=n;
    }
    static bool Search(int v,int i){
        if(++nodes>cap){capped=true;return false;}
        if(i==steps)return distance[v^goal]==1;
        for(int k=0;k<8;k++){
            int w=v^(1<<k);
            if(w==goal || banned[w] || occupied[w]!=1 || distance[w^goal]>steps-i)continue;
            if((distance[w^goal]==1)!=(i+1==steps))continue;
            route[i]=w;Cover(w,1);banned[w]=true;
            bool ok=Search(w,i+1);
            banned[w]=false;Cover(w,-1);if(ok)return true;if(capped)break;
        }
        return false;
    }
    public static void Main(string[] args){
        var charts=File.ReadLines(args[0]).Select(l=>new Chart(l)).ToList();
        var arms=File.ReadLines(args[1]).Select(l=>l.Split(',').Select(int.Parse).ToArray()).ToList();
        int target=int.Parse(args[3]),floor=int.Parse(args[4]),armEdges=arms[0].Length-1;
        cap=int.Parse(args[5]);
        for(int i=1;i<256;i++)distance[i]=distance[i&(i-1)]+1;
        int groups=(charts.Count+63)/64;
        var allowed=new ulong[groups*256];int[] best=new int[charts.Count];
        for(int c=0;c<charts.Count;c++){
            var h=charts[c];var native=new HashSet<int>(h.A.Concat(h.R));
            for(int x=1;x<256;x++){int v=x^h.V;
                if(!native.Contains(v) && distance[v^h.P]>1 && distance[v^h.U]>1)
                    allowed[(c>>6)*256+x]|=1UL<<(c%64);
            }
        }
        int[] perm=Enumerable.Range(0,8).ToArray(),map=new int[256],low=new int[256];
        for(int k=0;k<8;k++)low[1<<k]=k;
        int[] order=Enumerable.Range(1,armEdges).OrderBy(i=>i*67%(armEdges+1)).ToArray();
        int[] probes=new int[armEdges];long fits=0,open=0,searched=0;
        using(var output=new StreamWriter(args[2])){
            do{
                for(int v=1;v<256;v++)map[v]=map[v&(v-1)]|(1<<perm[low[v&-v]]);
                for(int g=0;g<arms.Count;g++){
                    var arm=arms[g];for(int j=0;j<probes.Length;j++)probes[j]=map[arm[order[j]]];
                    for(int block=0;block<groups;block++){
                        int pos=block*256;ulong bits=allowed[pos+probes[0]];
                        for(int j=1;bits!=0 && j<probes.Length;j++)bits&=allowed[pos+probes[j]];
                        for(int b=0;bits!=0;b++,bits>>=1)if((bits&1)!=0){
                            int c=block*64+b;var h=charts[c];fits++;goal=h.U;
                            int[] tail=arm.Select(v=>map[v]^h.V).ToArray();
                            Array.Clear(banned,0,256);
                            foreach(int x in h.A.Concat(h.R))banned[x]=true;
                            foreach(int x in tail){banned[x]=true;for(int k=0;k<8;k++)banned[x^(1<<k)]=true;}
                            banned[h.P]=true;banned[h.U]=false;
                            for(int length=target;length>=floor && length>best[c];length--){
                                steps=length-(h.A.Length-1)-(h.R.Length-1)-3-armEdges;
                                if(steps<distance[h.P^h.U] || (steps-distance[h.P^h.U])%2!=0)continue;
                                route=new int[steps+1];route[0]=h.P;route[steps]=h.U;
                                Cover(h.P,1);nodes=0;capped=false;bool hit=Search(h.P,1);Cover(h.P,-1);
                                searched+=nodes;if(capped)open++;
                                if(!hit)continue;
                                int[] snake=h.A.Concat(route.Select(v=>v+256)).Concat(h.R).Concat(tail.Select(v=>v+256)).ToArray();
                                best[c]=length;output.WriteLine("W "+c+" "+g+" "+length+" "+string.Join(",",snake));break;
                            }
                        }
                    }
                }
            }while(Next(perm));
            output.WriteLine("S "+fits+" "+searched+" "+open+" "+string.Join(",",best));
        }
    }
}
