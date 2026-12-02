using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

class Parents {
    static int[] wt=new int[512],power=Enumerable.Range(0,9).Select(i=>1<<i).ToArray();
    static NativeWalk[,] bank;
    static int[][] pTables=new int[362880][],iTables=new int[362880][];
    static Dictionary<int,int> registered=new Dictionary<int,int>();
    static StreamWriter output;
    static long pairs,charts,explored,queries,solutions;
    static bool stop;
    static int ticks;
    static int[] seen=new int[512],fqueue=new int[512],bqueue=new int[512];
    static int PermKey(int[] perm) {int z=0;for(int i=0;i<9;i++)z=z*9+perm[i];return z;}
    static int Image(int[] t,int x){return t[x&7]|t[8+((x>>3)&7)]|t[16+(x>>6)];}
    static int Register(int[] perm) {
        int code=PermKey(perm),id;
        if(registered.TryGetValue(code,out id))return id;
        id=registered.Count;registered[code]=id;
        int[] inverse=new int[9],p=pTables[id]=new int[24],r=iTables[id]=new int[24];
        for(int i=0;i<9;i++)inverse[perm[i]]=i;
        for(int chunk=0;chunk<3;chunk++)for(int v=1;v<8;v++){int j=v&(v-1),a=3*chunk+Array.IndexOf(power,v^j),k=chunk*8;p[k+v]=p[k+j]|(1<<perm[a]);r[k+v]=r[k+j]|(1<<inverse[a]);}
        return id;
    }
    class NativeWalk {
        public int[] q;public int[][] contacts,order;public int donor;public int[][] covers;
        public NativeWalk(int[] raw,int parent) {
            donor=parent;q=raw.Select(v=>v^raw[0]).ToArray();
            var at=new List<int>[512];for(int x=0;x<512;x++)at[x]=new List<int>();
            for(int i=0;i<q.Length;i++)at[q[i]].Add(i);
            contacts=new int[512][];
            for(int y=0;y<512;y++){var hits=new List<int>(at[y]);foreach(int bit in power)hits.AddRange(at[y^bit]);contacts[y]=hits.ToArray();}
            var defect=new List<int[]>();for(int i=0;i<q.Length;i++)foreach(int j in contacts[q[i]])if(j>i+1)defect.Add(new int[]{i,j});
            var endpoints=defect.SelectMany(e=>e).Distinct().ToArray();if(endpoints.Length>10||defect.Count==0)throw new Exception("Invalid defect bank");
            var minimal=new List<int>();
            for(int mask=0;mask<(1<<endpoints.Length);mask++){
                if(minimal.Any(m=>(m&mask)==m))continue;
                if(defect.All(e=>e.Any(i=>(mask&(1<<Array.IndexOf(endpoints,i)))!=0)))minimal.Add(mask);
            }
            covers=minimal.Select(mask=>endpoints.Where((i,k)=>(mask&(1<<k))!=0).ToArray()).ToArray();
            order=new int[2*q.Length][];
            for(int t=0;t<q.Length;t++)for(int rev=0;rev<2;rev++){
                int[] axes=new int[9];int used=0,n=0;
                for(int d=0;n<9 && d<q.Length;d++){
                    int left=t-1-d,right=t+d;
                    for(int k=0;k<2;k++){int j=((k^rev)==0)?right:left;if(j<0||j+1>=q.Length)continue;
                        int bit=q[j]^q[j+1];if((used&bit)!=0)continue;used|=bit;axes[n++]=Array.IndexOf(power,bit);}
                }
                for(int j=0;j<9;j++)if((used&(1<<j))==0)axes[n++]=j;
                order[2*t+rev]=axes;
            }
        }
    }

    static bool Reach(NativeWalk A,NativeWalk B,int[] p,int[] inv,int h,int hi,int[] starts,int[] sinks,out int[] result) {
        result=null;queries++;ticks++;int fh=0,ft=0,bh=0,bt=0;
        foreach(int start in starts){seen[start]=ticks;fqueue[ft++]=start;}
        foreach(int sink in sinks){if(seen[sink]==ticks)return false;seen[sink]=-ticks;bqueue[bt++]=sink;}
        while(fh<ft && bh<bt){
            bool pos=ft-fh<=bt-bh;int sign=pos?ticks:-ticks;
            int[] wave=pos?fqueue:bqueue;int next=pos?ft:bt;
            int i=pos?fqueue[fh++]:bqueue[bh++];int y=pos?(Image(p,B.q[i])^h):(Image(inv,A.q[i])^hi);
            var dest=pos?A:B;explored++;
            for(int j=i-1;j<=i+1;j+=2){
                if(j<0||j>=dest.q.Length||seen[j]==sign||wt[y^dest.q[j]]==1)continue;
                if(seen[j]==-sign)return false;seen[j]=sign;wave[next++]=j;
            }
            foreach(int j in dest.contacts[y]){
                if(Math.Abs(i-j)<=1||seen[j]==sign)continue;
                if(seen[j]==-sign)return false;seen[j]=sign;wave[next++]=j;
            }
            if(pos)ft=next;else bt=next;
        }
        bool forwardClosed=fh==ft;result=new int[A.q.Length];
        for(int i=0;i<result.Length;i++){
            bool move=forwardClosed?seen[i]==ticks:seen[i]!=-ticks;
            result[i]=move?(Image(p,B.q[i])^h):A.q[i];
        }
        return true;
    }
    static void Try(int left,int right,int rev,int[] perm,int h){
        int ix=Register(perm);int[] p=pTables[ix],inv=iTables[ix];int hi=Image(inv,h);
        var A=bank[left,0];var B=bank[right,rev];int[] q=null;charts++;
        foreach(int[] ca in A.covers){
            foreach(int[] cb in B.covers)if(Reach(A,B,p,inv,h,hi,ca,cb,out q))break;
            if(q!=null)break;
        }
        if(q==null)return;
        solutions++;output.WriteLine(left+" "+right+" "+rev+" "+string.Join(",",perm)+" "+h+" "+string.Join(",",q));
        output.Flush();stop=true;
    }
    static void Complete(int l,int r,int rev,int[] p,int used,int at,int pivot,HashSet<long> seenChart) {
        if(stop)return;
        while(at<9&&p[at]>=0)at++;
        if(at<9) {
            for(int j=0;j<9;j++)if((used&(1<<j))==0){p[at]=j;Complete(l,r,rev,p,used|(1<<j),at+1,pivot,seenChart);p[at]=-1;}
            return;
        }
        var A=bank[l,0];var B=bank[r,rev];int y=B.q[pivot],v=0;for(int j=0;j<9;j++)if((y&(1<<j))!=0)v|=1<<p[j];
        int h=A.q[pivot]^v;long key=((long)PermKey(p)<<9)|((uint)h);
        if(seenChart.Add(key))Try(l,r,rev,p,h);
    }
    static void Shared(int left,int right,int rev,int axes) {
        var A=bank[left,0];var B=bank[right,rev];var set=new HashSet<long>();
        for(int t=0;t+axes<A.q.Length && !stop;t++){
            int[] p=Enumerable.Repeat(-1,9).ToArray();int outUsed=0,n=0;
            for(int i=t;i+1<A.q.Length;i++){
                int x=B.q[i]^B.q[i+1],y=A.q[i]^A.q[i+1],id=Array.IndexOf(power,x);
                if(p[id]>=0){if((1<<p[id])!=y)break;}
                else{
                    if((outUsed&y)!=0)break;p[id]=Array.IndexOf(power,y);outUsed|=y;n++;
                    if(n==axes){Complete(left,right,rev,p,outUsed,0,t,set);break;}
                }
            }
        }
    }
    static void Pair(int left,int right,int rev,string mode,int top) {
        var A=bank[left,0];var B=bank[right,rev];pairs++;
        if(mode=="shared"){Shared(left,right,rev,top);return;}
        if(mode=="raw"){
            int[] p=Enumerable.Range(0,9).ToArray();for(int h=0;h<512 && !stop;h++)if((wt[h]&1)==0)Try(left,right,rev,p,h);return;
        }
        var seenChart=new HashSet<long>();
        var count=new Dictionary<int,int>();
        var keys=new Dictionary<int,int[]>();
        for(int k=0;k<A.order.Length&&!stop;k++){
            int[] p=new int[9];for(int j=0;j<9;j++)p[B.order[k][j]]=A.order[k][j];
            int id=PermKey(p);int point=B.q[k/2],im=0;for(int j=0;j<9;j++)if((point&(1<<j))!=0)im|=1<<p[j];
            int h=A.q[k/2]^im;long z=((long)id<<9)|((uint)h);
            if(mode=="pivot"&&!seenChart.Add(z))continue;
            if(mode=="pivot"){Try(left,right,rev,p,h);continue;}
            if(!keys.ContainsKey(id)){keys[id]=p;count[id]=0;}count[id]++;
        }
        if(mode=="top")foreach(int id in count.Keys.OrderByDescending(k=>count[k]).ThenBy(k=>k).Take(top))
            for(int h=0;h<512 && !stop;h++)if((wt[h]&1)==0)Try(left,right,rev,keys[id],h);
    }
    public static void Main(string[] args){
        for(int x=1;x<512;x++)wt[x]=1+wt[x&(x-1)];
        string[] lines=File.ReadAllLines(args[0]);bank=new NativeWalk[lines.Length,2];
        for(int i=0;i<lines.Length;i++){string[] s=lines[i].Split(' ');int[] q=Array.ConvertAll(s[1].Split(','),int.Parse);
            bank[i,0]=new NativeWalk(q,int.Parse(s[0]));bank[i,1]=new NativeWalk(q.Reverse().ToArray(),int.Parse(s[0]));}
        int start=int.Parse(args[3]),end=Math.Min(lines.Length,int.Parse(args[4])),top=int.Parse(args[5]);string mode=args[2];
        using(output=new StreamWriter(args[1])){
            for(int i=start;i<end&&!stop;i++)for(int j=bank[i,0].donor<0?i:i+1;j<lines.Length&&!stop;j++){
                if(bank[i,0].donor==bank[j,0].donor && bank[i,0].donor>=0)continue;
                if(args[6]=="coil" && bank[i,0].donor>=0 && bank[j,0].donor>=0)continue;
                for(int rev=0;rev<2&&!stop;rev++)Pair(i,j,rev,mode,top);
            }
            output.WriteLine("TOTAL "+pairs+" "+charts+" "+queries+" "+explored+" "+solutions+" "+registered.Count);
        }
    }
}
