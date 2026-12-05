using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

// Both arms retain their folded step words. Their sheets, relative
// translation and every vertex of the connecting path are free.
class FreeBridge {
    static int[] host,rightHost,word,rightWord,joined,root,value,walk,bridge,occupancy=new int[512];
    static int permutation,leftSwap,rightSwap;
    static int[] weight=new int[512],variable;
    static int remove,add,axis,other,cut,split,length,freeCount,maximumChoices;
    static long maximumNodes,baseNodes,shifts,consistent,assignments,nodes,unresolved,successful;
    static bool stopped,found;
    static StreamWriter output;
    static HashSet<string> archived=new HashSet<string>();
    static List<int> placements=new List<int>();
    static long knownHits;
    static string Word(int[] p,bool reverse){
        char[] result=new char[p.Length-1];int[] map=new int[512];int next=0;
        for(int i=0;i<result.Length;i++){
            int j=reverse?result.Length-1-i:i;
            int step=p[j]^p[j+1];if(map[step]==0)map[step]=++next;
            result[i]=(char)('a'+map[step]-1);
        }
        return new string(result);
    }
    static int Find(int a,ref int p){while(root[a]!=a){p^=value[a];a=root[a];}return a;}
    static bool Relate(int a,int b,int p){
        a=Find(a,ref p);b=Find(b,ref p);
        if(a==b)return p==0;root[b]=a;value[b]=p;return true;
    }
    static void Cover(int v,int change){
        occupancy[v]+=change;for(int k=0;k<9;k++)occupancy[v^(1<<k)]+=change;
    }
    static int[] seen=new int[512],distance=new int[512],queue=new int[512],degree=new int[512];
    static int epoch=0;
    static bool Connected(int from,int to,int remaining){
        epoch++;int front=0,back=1;queue[0]=from;seen[from]=epoch;distance[from]=0;
        int[] colours=new int[2];
        while(front<back){
            int v=queue[front++];degree[v]=0;colours[weight[v]&1]++;
            for(int k=0;k<9;k++){
                int w=v^(1<<k);
                if(w!=from && w!=to){
                    if(used[w])continue;
                    int permitted=(weight[w^from]==1?1:0)+(weight[w^to]==1?1:0);
                    if(occupancy[w]!=permitted)continue;
                }
                degree[v]++;
                if(seen[w]==epoch)continue;
                seen[w]=epoch;distance[w]=distance[v]+1;queue[back++]=w;
            }
        }
        if(seen[to]!=epoch || distance[to]>remaining || back<remaining+1)return false;
        int last=back;back=0;
        for(int j=0;j<last;j++){
            int v=queue[j];if(degree[v]<2 && v!=from && v!=to)queue[back++]=v;
        }
        for(front=0;front<back;front++){
            int v=queue[front];colours[weight[v]&1]--;
            for(int k=0;k<9;k++){
                int w=v^(1<<k);
                if(seen[w]==epoch && --degree[w]==1 && w!=from && w!=to)queue[back++]=w;
            }
        }
        int parity=weight[from]&1;
        return colours[parity]>=remaining/2+1 && colours[parity^1]>=(remaining+1)/2;
    }
    static void Extend(int from,int to,int step){
        if(found||stopped)return;
        if(++nodes-baseNodes>maximumNodes){stopped=true;return;}
        if(add>=25 && (step==1 || (step%9==0 && add-step>=12)) &&
                !Connected(from,to,add-step+1))return;
        if(step==add){
            if(weight[from^to]!=1)return;
            if(archived.Count>0){
                int[] p=walk.Take(cut+1).Concat(bridge).Concat(walk.Skip(cut+1)).ToArray();
                string f=Word(p,false),r=Word(p,true);
                if(archived.Contains(String.CompareOrdinal(f,r)<0?f:r)){knownHits++;return;}
            }
            found=true;return;
        }
        int left=add-step;
        for(int k=0;k<9;k++){
            int v=from^(1<<k);
            if(v==to || weight[v^to]>left)continue;
            // The only allowed neighbours in the occupied set are the
            // predecessor and, on the final interior step, the opposite tip.
            int demand=1+(left==1?1:0);
            if(occupancy[v]!=demand || (weight[v^to]==1)!=(left==1))continue;
            // An occupied vertex can have the same closed-neighbour count
            // as an available vertex, so distinguish actual occupancy.
            if(used[v])continue;
            used[v]=true;Cover(v,1);bridge[step-1]=v;
            Extend(v,to,step+1);
            Cover(v,-1);used[v]=false;
            if(found||stopped)return;
        }
    }
    static bool[] used=new bool[512];
    static void SearchSheets(){
        int[] rel=new int[length];variable=new int[length];
        var indices=new Dictionary<int,int>();bool[] fixedBit=new bool[2];
        freeCount=0;
        for(int j=0;j<length;j++){
            int p=0,r=Find(j,ref p);rel[j]=p;
            if(!indices.ContainsKey(r)){
                int f=(joined[j]>>axis)&1;
                indices[r]=fixedBit[f]?freeCount++:-1;fixedBit[f]=true;
            }
            variable[j]=indices[r];
        }
        if(freeCount>=30 || (1<<freeCount)>maximumChoices){unresolved++;return;}
        bool exhausted=true;
        for(int mask=0;mask<(1<<freeCount);mask++){
            assignments++;
            for(int j=0;j<length;j++){
                int s=rel[j]^(variable[j]<0?0:((mask>>variable[j])&1));
                int v=joined[j]^(s*(split|256));walk[j]=v;used[v]=true;Cover(v,1);
            }
            found=false;stopped=false;baseNodes=nodes;
            Extend(walk[cut],walk[cut+1],1);
            for(int j=0;j<length;j++){used[walk[j]]=false;Cover(walk[j],-1);}
            if(stopped)exhausted=false;
            if(found){
                successful++;
                if(successful<=16)output.WriteLine("W "+axis+" "+other+" "+cut+" "+leftSwap+" "+rightSwap+" "+
                    string.Join(",",walk.Take(cut+1).Concat(bridge).Concat(walk.Skip(cut+1))));
                // Existence at this length is decided for this placement.
                return;
            }
        }
        if(!exhausted)unresolved++;
    }
    static void Placement(int shift){
        shifts++;int n=host.Length,j=cut+remove;
        for(int t=0;t<=cut;t++)joined[t]=word[t];
        for(int t=j;t<n;t++)joined[cut+1+t-j]=rightWord[t]^shift;
        int[] first=Enumerable.Repeat(-1,256).ToArray(),next=new int[length];
        for(int t=0;t<length;t++){
            root[t]=t;value[t]=0;
            for(int k=-1;k<8;k++){
                int d=k<0?0:1<<k;
                for(int i=first[joined[t]^d];i>=0;i=next[i]){
                    bool edge=i+1==t && t!=cut+1;
                    if(d==split){if(!edge)return;}
                    else if(!Relate(i,t,edge?0:1))return;
                }
            }
            next[t]=first[joined[t]];first[joined[t]]=t;
        }
        consistent++;long before=successful;SearchSheets();
        if(successful>before)placements.Add((((permutation*81+axis*9+other)*512)+cut)*256+shift);
    }
    public static void Main(string[] args){
        host=File.ReadAllText(args[0]).Trim().Split(',').Select(int.Parse).ToArray();
        if(args[7]!="-")archived=new HashSet<string>(File.ReadLines(args[7]));
        rightHost=File.ReadAllText(args[8]).Trim().Split(',').Select(int.Parse).ToArray();
        var swaps=new List<int[]>{new int[]{0,0}};
        if(args[9]=="swaps")for(int x=0;x<8;x++)for(int y=x+1;y<8;y++)swaps.Add(new int[]{x,y});
        remove=int.Parse(args[2]);add=int.Parse(args[3]);maximumChoices=int.Parse(args[5]);maximumNodes=long.Parse(args[6]);
        int[] cuts=args[4].Split(',').Select(int.Parse).ToArray();
        for(int v=1;v<512;v++)weight[v]=weight[v&(v-1)]+1;
        length=host.Length-remove+1;joined=new int[length];root=new int[length];value=new int[length];
        walk=new int[length];bridge=new int[add-1];
        using(output=new StreamWriter(args[1])){
            for(axis=0;axis<9;axis++)for(other=axis+1;other<9;other++){
                split=1<<axis;word=host.Select(v=>((v&((1<<other)-1))|((v>>(other+1))<<other))^(((v>>other)&1)<<axis)).ToArray();
                int[] baseWord=rightHost.Select(v=>((v&((1<<other)-1))|((v>>(other+1))<<other))^(((v>>other)&1)<<axis)).ToArray();
                for(permutation=0;permutation<swaps.Count;permutation++){
                leftSwap=swaps[permutation][0];rightSwap=swaps[permutation][1];
                int pair=(1<<leftSwap)^(1<<rightSwap);
                rightWord=baseWord.Select(v=>v^(((((v>>leftSwap)^(v>>rightSwap))&1))*pair)).ToArray();
                int n=host.Length;int[,] bad=new int[256,n+1];
                for(int x=0;x<n;x++)for(int y=x+remove;y<n;y++){
                    int g=word[x]^rightWord[y]^split;bad[g,x]++;bad[g,y-remove+1]--;
                }
                for(int g=0;g<256;g++)for(int t=1;t<n;t++)bad[g,t]+=bad[g,t-1];
                foreach(int i in cuts){
                    cut=i;
                    for(int shift=0;shift<256;shift++){
                        int distance=weight[word[i]^rightWord[i+remove]^shift];
                        if(distance<=add && (distance%2)==(add%2) && bad[shift,i]==0)Placement(shift);
                    }
                }
                }
            }
            if(placements.Count>0)output.WriteLine("P "+string.Join(",",placements.OrderBy(v=>v)));
        }
        Console.WriteLine(shifts+" "+consistent+" "+assignments+" "+nodes+" "+unresolved+" "+successful+" "+knownHits);
    }
}
