using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

// Update the private neighbours of a parity support when one vertex is toggled.
class Support {
    static bool[] on=new bool[512];
    static int[] degree=new int[512],ports=new int[512],mask=new int[512];
    static byte[] copies=new byte[512*512];
    static int[] count=new int[512],a1=new int[512],a2=new int[512];
    static int zero,leaves,badLeaves,portCount,size,seed,total,passed,parent,offset,omitted,target;
    static void Book(int v,int d){
        if(!on[v])return;
        if(degree[v]==0)zero+=d;
        if(degree[v]==1){leaves+=d;if(ports[v]==0)badLeaves+=d;}
        if(ports[v]>0)portCount+=d;
    }
    static void Contact(int t,int m,int change){
        if(count[m]==1){
            int v=t^(1<<a1[m]);Book(v,-1);ports[v]+=change;Book(v,1);return;
        }
        if(count[m]!=2)return;
        int u=t^(1<<a1[m]),v2=t^(1<<a2[m]);int key=Math.Min(u,v2)*512+Math.Max(u,v2);
        int before=copies[key],after=before+change;copies[key]=(byte)after;
        if(before!=0&&after!=0)return;
        Book(u,-1);Book(v2,-1);degree[u]+=change;degree[v2]+=change;Book(u,1);Book(v2,1);
    }
    static void Toggle(int v,bool enabled){
        if(enabled){on[v]=true;Book(v,1);size++;}
        for(int j=0;j<9;j++){
            int t=v^(1<<j),old=mask[t],next=old^(1<<j);
            Contact(t,old,-1);mask[t]=next;Contact(t,next,1);
        }
        if(!enabled){Book(v,-1);on[v]=false;size--;}
    }
    static int Score(int v){
        int s=0;
        for(int j=0;j<9;j++){
            int t=v^(1<<j),m=mask[t];
            if(count[m]==1){int old=t^(1<<a1[m]);s+=degree[old]<=1?10:3;}
            if(count[m]==2){
                int a=t^(1<<a1[m]),b=t^(1<<a2[m]);
                if(copies[Math.Min(a,b)*512+Math.Max(a,b)]==1)s-=degree[a]<=2||degree[b]<=2?6:1;
            }
        }
        return s;
    }
    static int[] added=new int[4];
    static int perDrop,used;
    static void Enumerate(int[] pool,int start,int remain,int depth){
        if(used>=perDrop)return;
        if(remain==0){
            ++used;++total;
            int need=target-2*(size-1);
            if(zero!=0||leaves>2||(need==2&&(badLeaves!=0||portCount<2))
                    ||(need==1&&(portCount==0||(leaves==2&&badLeaves==2))))return;
            ++passed;
            Console.Write("C "+parent+" "+offset+" "+omitted);
            for(int i=0;i<depth;i++)Console.Write(" "+added[i]);
            Console.WriteLine();return;
        }
        for(int i=start;i<=pool.Length-remain && used<perDrop;i++){
            int v=pool[i];added[depth]=v;Toggle(v,true);
            Enumerate(pool,i+1,remain-1,depth+1);Toggle(v,false);
        }
    }
    static void Main(string[] args){
        for(int m=1;m<512;m++){
            var bits=Enumerable.Range(0,9).Where(j=>(m&(1<<j))!=0).ToArray();
            count[m]=bits.Length;a1[m]=bits[0];if(bits.Length>1)a2[m]=bits[1];
        }
        int perCase=int.Parse(args[2]);seed=int.Parse(args[3]);target=int.Parse(args[4]);
        string[] lines=File.ReadAllLines(args[0]);
        foreach(string profile in args[1].Split(',')){
            string[] edit=profile.Split(':');int drops=int.Parse(edit[0]),adds=int.Parse(edit[1]);
            if(drops>1||adds>3)throw new ArgumentException("Unsupported edit profile");
            for(parent=0;parent<lines.Length;parent++)for(offset=0;offset<2;offset++){
                int[] word=Array.ConvertAll(lines[parent].Split(','),int.Parse);
                int[] original=word.Where((v,i)=>i%2==offset).ToArray();
                int s=original.Length-drops+adds;if(s<95||s>97||2*s<target)continue;
                foreach(int v in original)Toggle(v,true);
                var rng=new Random(seed+parent*1009+offset*43+s*11);
                int parity=count[original[0]]%2;
                int[] outside=Enumerable.Range(0,512).Where(v=>count[v]%2==parity&&!on[v]).ToArray();
                int[] deletions=drops==0?new[]{-1}:original.OrderBy(v=>rng.Next()).ToArray();
                total=passed=0;
                perDrop=perCase==0?int.MaxValue:Math.Max(1,perCase/deletions.Length);
                foreach(int del in deletions){
                    omitted=del;if(del>=0)Toggle(del,false);
                    if(adds==1&&portCount==0)total+=Math.Min(perDrop,outside.Length);
                    else{
                        int[] pool=adds==0||perCase==0?outside:outside.OrderByDescending(Score).ThenBy(v=>rng.Next()).ToArray();
                        used=0;Enumerate(pool,0,adds,0);
                    }
                    if(del>=0)Toggle(del,true);
                }
                Console.WriteLine("F "+parent+" "+offset+" "+drops+" "+adds+" "+total+" "+passed);
                foreach(int v in original)Toggle(v,false);
            }
        }
    }
}
