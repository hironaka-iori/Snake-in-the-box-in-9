using System;

// Any extension beyond its first edge lies in one zero-contact component of the old path.
partial class Colour {
    static readonly int[] component=new int[512],visitedEpoch=new int[512],zeroQueue=new int[512],componentCapacity=new int[512];
    static int epoch;
    static long rightCuts,leftCuts;
    static int Remaining(int tip,int needed){
        if(needed<=0)return 0;
        ++epoch;
        int best=0,part=0;
        int sameParity=pop[tip]&1;
        for(int a=0;a<n;a++){
            int first=tip^(1<<a);
            if(taken[first] || contacts[first]!=1)continue;
            best=Math.Max(best,1);
            if(best>=needed)return needed;
            for(int b=0;b<n;b++){
                int x=first^(1<<b);
                if(taken[x] || contacts[x]!=0)continue;
                int id;
                if(visitedEpoch[x]==epoch)id=component[x];
                else{
                    id=part++;
                    int head=0,tail=1,same=0;zeroQueue[0]=x;visitedEpoch[x]=epoch;component[x]=id;
                    while(head<tail){
                        int v=zeroQueue[head++];
                        if((pop[v]&1)==sameParity)++same;
                        for(int c=0;c<n;c++){
                            int z=v^(1<<c);
                            if(visitedEpoch[z]==epoch || taken[z] || contacts[z]!=0)continue;
                            visitedEpoch[z]=epoch;component[z]=id;zeroQueue[tail++]=z;
                        }
                    }
                    componentCapacity[id]=1+Math.Min(2*same,2*(tail-same)+1);
                }
                best=Math.Max(best,componentCapacity[id]);
                if(best>=needed)return needed;
            }
        }
        return best;
    }
}
