using System;
using System.IO;
using System.Linq;

// On an aligned slice a visible coordinate must have precisely the same
// occurrence positions as the coordinate to which it is mapped.
class Visible {
    static readonly int[] pop=new int[512],left=new int[9],right=new int[9],savedLeft=new int[9],savedRight=new int[9];
    static readonly int[] permutation=new int[9],chosenMap=new int[9];
    static int best,donor,direction,cutA,cutB,maskA,maskB,examinedSource,examinedDirection;
    static long alignments,centrePass,windows;
    static int[] Steps(string line){
        int[] q=Array.ConvertAll(line.Split(','),int.Parse);
        int[] s=new int[q.Length-1];
        for(int i=0;i<s.Length;i++){
            int diff=q[i]^q[i+1];
            if(diff==0 || (diff&(diff-1))!=0)throw new Exception("Invalid edge");
            int j=0;while((1<<j)!=diff)j++;
            s[i]=j;
        }
        return s;
    }
    static bool Include(int[] a,int[] b,int i,int j,int length,ref int badA,ref int badB){
        for(int k=0;k<length;k++){
            int u=a[i+k],v=b[j+k],x=1<<u,y=1<<v;
            if((left[u]&y)!=0)continue;
            if(left[u]!=0){badA|=x;if(pop[badA]>3)return false;}
            if(right[v]!=0){badB|=y;if(pop[badB]>3)return false;}
            left[u]|=y;right[v]|=x;
        }
        return true;
    }
    static bool Enough(bool record){
        int freeA=0,freeB=0,count=0,ma=0,mb=0;
        if(record)for(int u=0;u<9;u++)permutation[u]=-1;
        for(int u=0;u<9;u++){
            if(left[u]==0)freeA|=1<<u;
            if(right[u]==0)freeB|=1<<u;
            int axis=left[u];
            if(axis==0 || (axis&(axis-1))!=0)continue;
            int v=Bit(axis);
            if(right[v]!=(1<<u))continue;
            if(count<6 && record){permutation[u]=v;ma|=1<<u;mb|=axis;}
            count++;
        }
        if(count+Math.Min(pop[freeA],pop[freeB])<6)return false;
        if(record){
            while(count<6){
                int x=freeA&-freeA,y=freeB&-freeB;
                permutation[Bit(x)]=Bit(y);ma|=x;mb|=y;
                freeA^=x;freeB^=y;count++;
            }
            maskA=ma;maskB=mb;Array.Copy(permutation,chosenMap,9);
        }
        return true;
    }
    static int Bit(int x){int n=0;while((1<<n)!=x)n++;return n;}
    static void Save(int length,int x,int y){
        if(length<=best || !Enough(true))return;
        best=length;donor=examinedSource;direction=examinedDirection;cutA=x;cutB=y;
    }
    static void Diagonal(int[] a,int[] b,int i,int j,int overlap,int floor){
        int need=Math.Max(best+1,floor);
        if(need>overlap)return;
        ++alignments;
        // All possible windows of at least 'need' along this alignment
        // contain its central intersection. Reject it once, from exact masks.
        int slack=overlap-need,centralStart=Math.Min(slack,need),centralEnd=need;
        int bl=0,br=0;Array.Clear(left,0,9);Array.Clear(right,0,9);
        if(!Include(a,b,i+centralStart,j+centralStart,centralEnd-centralStart,ref bl,ref br) || !Enough(false))return;
        centrePass++;Array.Copy(left,savedLeft,9);Array.Copy(right,savedRight,9);
        for(int start=0;start<=slack;start++){
            int width=Math.Max(need,best+1);
            if(start+width>overlap)break;
            int ba=bl,bb=br;Array.Copy(savedLeft,left,9);Array.Copy(savedRight,right,9);
            // If the central intersection is empty, it has no preloaded edges.
            int firstEnd=Math.Max(start,centralStart);
            int secondStart=Math.Max(start,centralEnd);
            ++windows;
            if(!Include(a,b,i+start,j+start,firstEnd-start,ref ba,ref bb) ||
               !Include(a,b,i+secondStart,j+secondStart,start+width-secondStart,ref ba,ref bb) || !Enough(false))continue;
            Save(width,i+start,j+start);
            while(start+width<overlap){
                int at=start+width;
                if(!Include(a,b,i+at,j+at,1,ref ba,ref bb) || !Enough(false))break;
                Save(++width,i+start,j+start);
            }
        }
    }
    static void Search(int[] b,int[][] inputs,int floor){
        for(int s=0;s<inputs.Length;s++){
            examinedSource=s/2;examinedDirection=s%2;int[] a=inputs[s];
            int min=Math.Max(floor,best+1);
            for(int delta=min-b.Length;delta<=a.Length-min;delta++){
                int i=Math.Max(delta,0),j=Math.Max(-delta,0);
                Diagonal(a,b,i,j,Math.Min(a.Length-i,b.Length-j),floor);
            }
        }
    }
    static void Main(string[] args){
        for(int i=1;i<512;i++)pop[i]=pop[i>>1]+(i&1);
        int[][] probes=File.ReadAllLines(args[0]).Select(Steps).ToArray();
        var sources=File.ReadAllLines(args[1]).Select(Steps).ToArray();
        var inputs=new int[sources.Length*2][];
        for(int i=0;i<sources.Length;i++){inputs[2*i]=sources[i];inputs[2*i+1]=sources[i].Reverse().ToArray();}
        using(var file=new StreamWriter(args[2])){
            for(int k=0;k<probes.Length;k++){
                best=0;alignments=centrePass=windows=0;
                Search(probes[k],inputs,152);
                if(best==0)Search(probes[k],inputs,1);
                file.WriteLine(String.Join(" ",new long[]{k,best,donor,direction,cutA,cutB,maskA,maskB,alignments,centrePass,windows})+
                    " "+String.Join(",",chosenMap));file.Flush();
            }
        }
    }
}
