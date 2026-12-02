using System;
using System.Collections.Generic;
using System.Linq;
using System.IO;

class Connect {
    static int n,H,k,cap,goal,lo,hi,delta,id;static int[] donor,at,min,max,contacts,blocked,pA,pB,port;
    static int[,] neighbours;static bool[] retained;static int[] best={-1,-1,-1};static StreamWriter writer;
    static long scans,forests,bothReach,states,solutions,caps;static int tree;static bool timed,stop;
    static int weight(int x){int n=0;while(x!=0){x&=x-1;n++;}return n;}
    static bool Adj(int x,int y){int z=x^y;return z!=0&&(z&(z-1))==0;}
    static void report(int left,int right) {
        solutions++;int E=donor.Length-1+left+right;
        int category=(left>k?1:0)+(right>k?1:0);
        if(E<=best[category])return;best[category]=E;
        var q=donor.Take(lo+1).Concat(pA.Take(left-1)).Concat(donor.Skip(lo).Take(hi-lo+1).Select(v=>v^delta))
                   .Concat(pB.Take(right-1)).Concat(donor.Skip(hi)).ToArray();
        writer.WriteLine("W "+id+" "+delta+" "+lo+" "+hi+" "+left+" "+right+" "+string.Join(",",q));writer.Flush();
        if(E>=goal)stop=true;
    }
    static void Visit(int side,int cur,int depth,int left) {
        if(stop||timed)return;if(++tree>cap){timed=true;return;}
        int end=port[side*2+1],start=port[side*2];int[] path=side==0?pA:pB;
        for(int b=0;b<n && !timed&&!stop;b++){
            int v=neighbours[cur,b];if(retained[v]||blocked[v]!=(depth==0?0:1))continue;
            bool finish=Adj(v,end);
            if(contacts[v]!=(depth==0?1:0)+(finish?1:0))continue;
            path[depth]=v;blocked[v]++;for(int j=0;j<n;j++)blocked[neighbours[v,j]]++;
            if(finish){if(side==0)Visit(1,port[2],0,depth+2);else report(left,depth+2);}
            else Visit(side,v,depth+1,left);
            blocked[v]--;for(int j=0;j<n;j++)blocked[neighbours[v,j]]--;
        }
    }
    static bool Reach(int side) {
        int s=port[2*side],e=port[2*side+1];var seen=new bool[H];var queue=new int[H];int head=0,tail=1;queue[0]=s;seen[s]=true;
        while(head<tail){int u=queue[head++];
            for(int b=0;b<n;b++){int v=neighbours[u,b];if(seen[v]||retained[v])continue;bool finish=Adj(v,e);
                if(contacts[v]!=(u==s?1:0)+(finish?1:0))continue;
                if(finish)return true;seen[v]=true;queue[tail++]=v;
            }
        }return false;
    }
    static void add(int v){retained[v]=true;for(int b=0;b<n;b++)contacts[neighbours[v,b]]++;}
    static void chart(){
        forests++;Array.Clear(retained,0,H);Array.Clear(contacts,0,H);
        for(int j=0;j<=lo;j++)add(donor[j]);for(int j=lo;j<=hi;j++)add(donor[j]^delta);for(int j=hi;j<donor.Length;j++)add(donor[j]);
        port[0]=donor[lo];port[1]=port[0]^delta;port[3]=donor[hi];port[2]=port[3]^delta;
        if(!Reach(0)||!Reach(1))return;bothReach++;tree=0;timed=false;Visit(0,port[0],0,0);states+=tree;if(timed)caps++;
    }
    static void calculate(){
        int m=donor.Length;min=new int[m];max=new int[m];at=Enumerable.Repeat(-1,H).ToArray();for(int i=0;i<m;i++)at[donor[i]]=i;
        for(delta=1;delta<H&&!stop;delta++){if(weight(delta)!=k)continue;scans+=(long)(m-1)*(m-2)/2;
            for(int i=0;i<m;i++){int v=donor[i]^delta;min[i]=at[v]>=0?at[v]:m;max[i]=at[v];
                for(int b=0;b<n;b++){int j=at[neighbours[v,b]];if(j<0)continue;min[i]=Math.Min(min[i],j);max[i]=Math.Max(max[i],j);}}
            for(lo=0;lo<m-2&&!stop;lo++){int a=m,z=-1;
                for(hi=lo;hi<m&&!stop;hi++){a=Math.Min(a,min[hi]);z=Math.Max(z,max[hi]);if(a<=lo)break;
                    if(hi>=lo+2&&z<hi)chart();}
            }
        }
    }
    static void Main(string[] args){
        var bank=File.ReadAllLines(args[0]);n=int.Parse(args[2]);H=1<<n;k=int.Parse(args[3]);cap=int.Parse(args[4]);goal=int.Parse(args[5]);
        port=new int[4];contacts=new int[H];blocked=new int[H];retained=new bool[H];neighbours=new int[H,n];pA=new int[H];pB=new int[H];
        for(int x=0;x<H;x++)for(int b=0;b<n;b++)neighbours[x,b]=x^(1<<b);
        using(writer=new StreamWriter(args[1]))for(id=0;id<bank.Length&&!stop;id++){
            donor=Array.ConvertAll(bank[id].Split(','),int.Parse);scans=forests=bothReach=states=solutions=caps=0;calculate();
            writer.WriteLine("S "+id+" "+scans+" "+forests+" "+bothReach+" "+states+" "+solutions+" "+caps);writer.Flush();
        }
    }
}
