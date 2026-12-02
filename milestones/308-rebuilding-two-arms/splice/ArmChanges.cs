using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

partial class Replay {
    static bool changedOnly, allowBlocks;
    static string segmentMode;
    static StreamWriter armSummary,resultKeys;

    static void Neighbours(int[] count,int v,int add){
        count[v]+=add;
        for(int j=0;j<n;j++)count[v^(1<<j)]+=add;
    }

    // A suffix under a fixed isometry is induced. A cut is legal precisely
    // when its two sides have a unique cross contact and that contact is
    // the unit edge joining the consecutive vertices at the cut.
    static void Cuts(int[] p,int[] image,int[] left,int[] right,HashSet<string> variants){
        Array.Clear(left,0,size);Array.Clear(right,0,size);
        foreach(int v in image)Neighbours(right,v,1);
        int crossing=0;
        for(int k=0;k+1<p.Length;k++){
            int v=p[k],w=image[k];
            crossing-=left[w];Neighbours(right,w,-1);
            crossing+=right[v];Neighbours(left,v,1);
            if(crossing!=1 || weight[v^image[k+1]]!=1)continue;
            int[] q=(int[])p.Clone();
            Array.Copy(image,k+1,q,k+1,p.Length-k-1);
            variants.Add(Normal(q,0,q.Length-1));
        }
    }
    static void InteriorBlocks(int[] p,int[] positions,int delta,int[][] near,int[] degrees,HashSet<string> variants){
        for(int j=0;j<p.Length;j++){
            int translated=p[j]^delta,degree=0;
            for(int a=-1;a<n;a++){
                int v=a<0?translated:translated^(1<<a);
                if(positions[v]>=0)near[j][degree++]=positions[v];
            }
            degrees[j]=degree;
        }
        // The two admissible joining edges are the only permitted contacts.
        // The contact relation determined by translation is symmetric.
        for(int l=0;l+2<p.Length;l++){
            if(((p[l]^p[l+1])&delta)==0)continue;
            int crossing=0;
            for(int r=l+1;r+1<p.Length;r++){
                int inside=0;
                for(int k=0;k<degrees[r];k++)if(near[r][k]>l && near[r][k]<r)inside++;
                crossing+=degrees[r]-2*inside;
                if(crossing!=2 || ((p[r]^p[r+1])&delta)==0)continue;
                int[] q=(int[])p.Clone();
                for(int j=l+1;j<=r;j++)q[j]^=delta;
                variants.Add(Normal(q,0,q.Length-1));
            }
        }
    }
    static HashSet<string> Rebuilt(int[][] donors,int length){
        var original=new HashSet<string>();
        foreach(var p in donors){
            for(int j=0;j+length<p.Length;j++){
                int gap=Math.Min(j,p.Length-1-j-length);
                if(segmentMode=="terminal" && gap!=0 || segmentMode=="rim" && gap>limit-target)continue;
                original.Add(Normal(p,j,j+length));original.Add(Normal(p,j+length,j));
            }
        }
        var variants=new HashSet<string>(original);
        int[] left=new int[size],right=new int[size],image=new int[length+1],positions=new int[size],degrees=new int[length+1];
        var near=Enumerable.Range(0,length+1).Select(i=>new int[n+1]).ToArray();
        foreach(string word in original){
            int[] p=new int[length+1];
            for(int j=0;j<length;j++)p[j+1]=p[j]^(1<<(word[j]-'0'));
            if(allowBlocks){
                for(int j=0;j<size;j++)positions[j]=-1;
                for(int j=0;j<p.Length;j++)positions[p[j]]=j;
            }
            for(int a=0;a<n;a++)for(int b=0;b<a;b++){
                int delta=(1<<a)|(1<<b);
                if(allowBlocks)InteriorBlocks(p,positions,delta,near,degrees,variants);
                for(int j=0;j<=length;j++)image[j]=p[j]^delta;
                Cuts(p,image,left,right,variants);
                for(int j=0;j<=length;j++)
                    image[j]=weight[p[j]&delta]==1?p[j]^delta:p[j];
                Cuts(p,image,left,right,variants);
                for(int j=0;j<=length;j++)image[j]^=delta;
                Cuts(p,image,left,right,variants);
            }
        }
        int all=variants.Count;
        if(changedOnly)variants.ExceptWith(Segments(donors,length,false));
        armSummary.WriteLine(String.Join(" ",length,original.Count,all,variants.Count));
        armSummary.Flush();
        return variants;
    }
    public static void StartSplice(string[] args){
        segmentMode=args[8];changedOnly=args[9]=="fresh";allowBlocks=args[10]=="blocks";
        using(armSummary=new StreamWriter(Path.Combine(args[7],"arms.txt")))
        using(resultKeys=new StreamWriter(args[11]))Anchors(args);
    }
}
class SpliceMain {static void Main(string[] args){Replay.StartSplice(args);}}
