using System;

partial class Slide {
    static readonly int[] seen=new int[512],order=new int[512],lowLink=new int[512],keep=new int[512];
    static readonly int[] ends1=new int[2304],ends2=new int[2304],member=new int[512];
    static int timer,stack,distal,capacity,blockStamp,blocksUsed;

    static bool VisitBlock(int v,int from) {
        seen[v]=stamp;order[v]=lowLink[v]=++timer;
        bool hasStart=v==a;
        for(int axis=0;axis<dim;axis++) {
            int z=nb[v,axis];
            if((active[z]!=stamp && z!=a) || z==from)continue;
            if(seen[z]==stamp){
                if(order[z]<order[v]) {
                    ends1[stack]=v;ends2[stack++]=z;
                    lowLink[v]=Math.Min(lowLink[v],order[z]);
                }
                continue;
            }
            int bottom=stack;ends1[stack]=v;ends2[stack++]=z;
            bool childContainsStart=VisitBlock(z,v);
            hasStart|=childContainsStart;lowLink[v]=Math.Min(lowLink[v],lowLink[z]);
            if(lowLink[z]<order[v])continue;
            if(childContainsStart){
                ++blockStamp;++blocksUsed;int even=0,odd=0;
                for(int e=bottom;e<stack;e++){
                    int p=ends1[e],q=ends2[e];
                    if(member[p]!=blockStamp){member[p]=blockStamp;keep[p]=stamp;if((weight[p]&1)==0)even++;else odd++;}
                    if(member[q]!=blockStamp){member[q]=blockStamp;keep[q]=stamp;if((weight[q]&1)==0)even++;else odd++;}
                }
                if(member[distal]!=blockStamp)throw new Exception("Broken block incidence chain");
                if(((weight[distal]^weight[v])&1)!=0)capacity+=2*Math.Min(even,odd)-1;
                else if((weight[v]&1)==0)capacity+=2*Math.Min(even-1,odd);
                else capacity+=2*Math.Min(even,odd-1);
                distal=v;
            }
            stack=bottom;
        }
        return hasStart;
    }
    static bool BlockCapacity() {
        timer=stack=capacity=blocksUsed=0;distal=a;
        if(!VisitBlock(b,-1))return false;
        if(stack!=0 || distal!=b)throw new Exception("Incomplete block decomposition");
        if(blocksUsed>1)++chainSplits;
        if(capacity<Math.Max(2,w-2))return false;
        for(int k=0;k<size;k++)if(active[k]==stamp && keep[k]!=stamp){active[k]=0;++branchRemovals;}
        return true;
    }
}
