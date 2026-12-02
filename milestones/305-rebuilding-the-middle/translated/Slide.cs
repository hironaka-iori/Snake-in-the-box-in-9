using System;
using System.IO;
using System.Collections.Generic;
using System.Linq;

// Retain the donor's actual prefix and suffix. Apply an arbitrary translation
// and one permitted coordinate permutation to the suffix, then rebuild the gap.
partial class Slide {
    static int dim,size,target,maxArm,minWidth,maxWidth,minArm,maxSwaps;
    static int donor,i,j,w,offset,sw1,sw2,a,b,cutBudget;
    static int[] path,perm,inv,weight,firstTip=new int[512],lastTip=new int[512];
    static int[] mapFirst=new int[512],dist=new int[512],queue=new int[512],active=new int[512],chain=new int[513];
    static int stamp;
    static int[,] nb=new int[512,9];
    static readonly int[] forbidden=new int[512];
    static long visits,cap,localNodes,residualQueries;
    static bool record,paused,win,relocated,blocks;
    static int lastMoved;
    static long blockExclusions,branchRemovals,chainSplits;
    static StreamWriter outp;
    static HashSet<string> emitted=new HashSet<string>();
    static long[,] stats;

    static string Shape(int[] q,bool reverse) {
        var labels=new int[dim];int rank=0;var word=new char[q.Length-1];
        for(int k=0;k<word.Length;k++){
            int p=reverse?word.Length-k:k;
            int x=q[p]^q[reverse?p-1:p+1];int axis=0;while((1<<axis)!=x)axis++;
            if(labels[axis]==0)labels[axis]=++rank;word[k]=(char)('0'+labels[axis]-1);
        }
        return new string(word);
    }
    static void Save(int used) {
        int edges=i+used+path.Length-1-j;
        if(edges<target-2)return;
        if(edges==target)++stats[w,7];else ++stats[w,8];
        int[] q=new int[edges+1];
        Array.Copy(path,q,i+1);
        for(int k=1;k<used;k++)q[i+k]=chain[k];
        for(int k=j;k<path.Length;k++)q[i+used+k-j]=perm[path[k]]^offset;
        string f=Shape(q,false),r=Shape(q,true);
        if(emitted.Add(string.CompareOrdinal(f,r)<=0?f:r)){
            outp.WriteLine("PATH "+donor+" "+i+" "+j+" "+offset+" "+sw1+" "+sw2+" "+string.Join(",",q));outp.Flush();
        }
        if(record && edges==target)win=true;
    }
    static bool Allowed(int v) {return v!=a && v!=b && firstTip[v]>=i && lastTip[inv[v^offset]]<=j;}

    static bool Capacity() {
        // A breadth-first search from the final tip supplies true distance
        // lower bounds and an upper bound on available sites of each parity.
        ++residualQueries;++stamp;
        int read=0,end=1,even=0,odd=0;queue[0]=b;active[b]=stamp;dist[b]=0;
        while(read<end){
            int v=queue[read++],d=dist[v];
            if(v!=b && weight[v^a]==1)continue; // such a site can occur only at the first step
            if(d>=w-1)continue;
            for(int ax=0;ax<dim;ax++){
                int x=nb[v,ax];if(active[x]==stamp || !Allowed(x))continue;
                active[x]=stamp;dist[x]=d+1;queue[end++]=x;
                if((weight[x^a]&1)==0)even++;else odd++;
            }
        }
        // Include target-2 constructions when feasible; no positive is inferred
        // from counts alone. The target itself always requires two more edges.
        int wanted=Math.Max(2,w-2);
        return odd>=wanted/2 && even>=(wanted-1)/2;
    }
    static void Walk(int tip,int used) {
        if(win || paused)return;
        if((cap>0 && visits>=cap) || (cutBudget>0 && localNodes>=cutBudget)){paused=true;return;}
        ++localNodes;++visits;
        if(weight[tip^b]==1){Save(used+1);return;}
        if(used+1>=w)return;
        for(int ax=0;ax<dim;ax++)++forbidden[nb[tip,ax]];
        ++forbidden[tip];
        for(int ax=0;ax<dim;ax++){
            int x=nb[tip,ax];
            // tip accounts for exactly one contribution to its own neighbour.
            if(forbidden[x]!=1 || active[x]!=stamp || x==b || used+1+dist[x]>w)continue;
            chain[used+1]=x;Walk(x,used+1);
            if(win || paused)break;
        }
        --forbidden[tip];for(int ax=0;ax<dim;ax++)--forbidden[nb[tip,ax]];
    }
    static void Place(int sum,int low,int high) {
        // The minimum cross-contact index is monotone as the retained
        // suffix grows, so all incompatible placements can be skipped.
        int minCross=size+1,jmax=path.Length-1-(sum-high);
        for(int k=path.Length-1;k>jmax;k--)minCross=Math.Min(minCross,mapFirst[k]);
        for(i=high;i>=low;i--){
            j=path.Length-1-(sum-i);minCross=Math.Min(minCross,mapFirst[j]);
            if(i>=minCross || (relocated && j>lastMoved))continue;
            ++stats[w,0];a=path[i];b=perm[path[j]]^offset;
            int d=weight[a^b];if(d>w || (d&1)!=(w&1))continue;
            ++stats[w,1];if(d<2)continue;
            bool left=false,right=false;
            for(int ax=0;ax<dim;ax++){
                left|=Allowed(nb[a,ax]);right|=Allowed(nb[b,ax]);
            }
            if(!left || !right)continue;
            ++stats[w,2];if(!Capacity())continue;
            ++stats[w,3];
            if(blocks && !BlockCapacity()){++blockExclusions;continue;}
            localNodes=0;paused=false;chain[0]=a;Walk(a,0);
            stats[w,4]+=localNodes;
            if(paused)++stats[w,5];else ++stats[w,6];
            if(win || (cap>0 && visits>=cap))return;
        }
    }
    static void Permute(int x,int y) {
        sw1=x;sw2=y;
        for(int v=0;v<size;v++){
            int u=v;
            if(x>=0 && (((v>>x)^(v>>y))&1)!=0)u^=(1<<x)|(1<<y);
            perm[v]=u;inv[u]=v;
        }
        int least=Math.Max(minArm,target-maxWidth-maxArm);
        int maxJ=path.Length-1-least;
        for(offset=0;offset<size;offset++){
            // The final endpoints must have the parity of the requested path.
            int end=perm[path[path.Length-1]]^offset;
            if(((weight[end^path[0]]^target)&1)!=0 || firstTip[end]<=least)continue;
            if(lastTip[inv[path[0]^offset]]>=maxJ)continue;
            lastMoved=-1;
            for(int k=0;k<path.Length;k++){
                int image=perm[path[k]]^offset;
                mapFirst[k]=firstTip[image];if(image!=path[k])lastMoved=k;
            }
            if(relocated && lastMoved<0)continue;
            for(w=minWidth;w<=maxWidth;w++){
                int sum=target-w;
                int low=Math.Max(minArm,sum-maxArm),high=Math.Min(maxArm,sum-minArm);
                Place(sum,low,high);
                if(win || (cap>0 && visits>=cap))return;
            }
        }
    }
    static void Main(string[] args) {
        dim=int.Parse(args[1]);size=1<<dim;target=int.Parse(args[2]);maxArm=int.Parse(args[3]);
        minWidth=int.Parse(args[4]);maxWidth=int.Parse(args[5]);minArm=int.Parse(args[6]);
        maxSwaps=int.Parse(args[7]);cutBudget=int.Parse(args[8]);cap=long.Parse(args[9]);
        int start=int.Parse(args[10]),stop=int.Parse(args[11]);
        record=dim==9 && target>=192;relocated=args[13]=="moved";blocks=args[14]=="blocks";
        int[][] donors=File.ReadAllLines(args[0]).Select(s=>Array.ConvertAll(s.Split(','),int.Parse)).ToArray();
        weight=new int[size];perm=new int[size];inv=new int[size];stats=new long[maxWidth+1,9];
        for(int v=0;v<size;v++){if(v>0)weight[v]=weight[v>>1]+(v&1);for(int k=0;k<dim;k++)nb[v,k]=v^(1<<k);}
        int finished=0;
        using(outp=new StreamWriter(args[12])){
            for(donor=start;donor<stop;donor++){
                path=donors[donor];for(int v=0;v<size;v++){firstTip[v]=size+1;lastTip[v]=-1;}
                for(int k=0;k<path.Length;k++){
                    int t=path[k];firstTip[t]=Math.Min(firstTip[t],k);lastTip[t]=k;
                    for(int ax=0;ax<dim;ax++){int v=nb[t,ax];firstTip[v]=Math.Min(firstTip[v],k);lastTip[v]=k;}
                }
                Permute(-1,-1);
                if(maxSwaps>0)
                    for(int x=0;x<dim && !win && (cap==0 || visits<cap);x++)
                        for(int y=x+1;y<dim && !win && (cap==0 || visits<cap);y++)Permute(x,y);
                if(win || (cap>0 && visits>=cap))break;
                ++finished;
            }
            outp.WriteLine("TOTAL "+finished+" "+visits+" "+residualQueries);
            outp.WriteLine("BLOCKS "+blockExclusions+" "+branchRemovals+" "+chainSplits);
            for(int k=minWidth;k<=maxWidth;k++){
                var row=new long[9];for(int j=0;j<row.Length;j++)row[j]=stats[k,j];
                outp.WriteLine("WIDTH "+k+" "+string.Join(" ",row));
            }
        }
    }
}
