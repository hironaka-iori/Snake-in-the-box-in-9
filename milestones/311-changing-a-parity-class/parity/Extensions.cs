using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

class Extensions {
    static int[] masks=new int[512],pop=new int[512],axis=new int[512],degree=new int[512],single=new int[512];
    static bool[] on=new bool[512];
    static byte[] multiplicity=new byte[512*512];
    static int[] baseSet,outside,deleted,inserted=new int[256],viable=new int[256];
    static int capZero,capOne,isolated,leaves,unusableEnds,ports,size,loss,target,original;
    static long families,surviving,states,emitted,trial,step,phase;

    static void Book(int v,int sign) {
        if(!on[v])return;
        int d=degree[v],s=single[v];
        if(d+s==0)capZero+=sign;
        if(d+s==1)capOne+=sign;
        if(d==0)isolated+=sign;
        if(d==1){leaves+=sign;if(s==0)unusableEnds+=sign;}
        if(s>0)ports+=sign;
    }
    static void Adjust(int t,int mask,int sign) {
        int c=pop[mask];
        if(c==1){
            int v=t^(1<<axis[mask]);
            Book(v,-1);single[v]+=sign;Book(v,1);return;
        }
        if(c!=2)return;
        int b=mask&-mask,u=t^(1<<axis[b]),w=t^(1<<axis[mask^b]);
        int index=(Math.Min(u,w)<<9)|Math.Max(u,w);
        int old=multiplicity[index],after=old+sign;
        multiplicity[index]=(byte)after;
        if(old>0 && after>0)return;
        Book(u,-1);Book(w,-1);degree[u]+=sign;degree[w]+=sign;Book(u,1);Book(w,1);
    }
    static void Toggle(int v,bool add) {
        if(add){on[v]=true;Book(v,1);size++;}
        for(int j=0;j<9;j++) {
            int t=v^(1<<j),old=masks[t],next=old^(1<<j);
            Adjust(t,old,-1);masks[t]=next;Adjust(t,next,1);
        }
        if(!add){Book(v,-1);on[v]=false;size--;}
    }
    static void Extend(int first,int count,int depth) {
        states++;
        if(capZero>0||capOne>2)return;
        int need=target-2*(size-1);
        if(need<=2 && isolated==0 && leaves<=2 && ports>=need && !(need==2 && unusableEnds>0)) {
            emitted++;
            Console.WriteLine("S "+string.Join(",",deleted)+" "+string.Join(",",inserted.Take(depth)));
        }
        if(2*(size+count-first)<target)return;
        for(int j=first;j<count;j++) {
            int x=viable[j];inserted[depth]=x;
            Toggle(x,true);Extend(j+1,count,depth+1);Toggle(x,false);
        }
    }
    static void Examine() {
        long rank=trial++;
        if(rank%step!=phase)return;
        families++;
        if(capZero>0||capOne>2)return;
        int n=0;
        foreach(int x in outside) {
            int available=0;
            for(int j=0;j<9 && available<=1;j++)if(pop[masks[x^(1<<j)]]<=1)available++;
            if(available==0 || (available==1 && capOne==2))continue;
            Toggle(x,true);
            if(capZero==0 && capOne<=2)viable[n++]=x;
            Toggle(x,false);
        }
        if(2*(size+n)<target)return;
        surviving++;Extend(0,n,0);
    }
    static void Remove(int from,int depth) {
        if(depth==loss){Examine();return;}
        for(int i=from;i<=original-(loss-depth);i++) {
            int v=baseSet[i];deleted[depth]=v;
            Toggle(v,false);Remove(i+1,depth+1);Toggle(v,true);
        }
    }
    static void Main(string[] args) {
        for(int i=1;i<512;i++)pop[i]=pop[i>>1]+(i&1);
        for(int i=0;i<9;i++)axis[1<<i]=i;
        loss=int.Parse(args[1]);target=int.Parse(args[2]);step=long.Parse(args[3]);phase=long.Parse(args[4]);
        deleted=new int[loss];
        foreach(string line in File.ReadLines(args[0])) {
            string[] f=line.Split(' ');
            baseSet=Array.ConvertAll(f[1].Split(','),int.Parse);original=baseSet.Length;
            foreach(int v in baseSet)Toggle(v,true);
            outside=Enumerable.Range(0,512).Where(x=>!on[x] && (pop[x]&1)==(pop[baseSet[0]]&1)).ToArray();
            families=surviving=states=emitted=trial=0;
            Console.WriteLine("P "+f[0]);Remove(0,0);
            Console.WriteLine("F "+trial+" "+families+" "+surviving+" "+states+" "+emitted);
            foreach(int v in baseSet)Toggle(v,false);
        }
    }
}
