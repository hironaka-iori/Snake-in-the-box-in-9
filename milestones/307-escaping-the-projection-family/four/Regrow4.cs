using System;

partial class Colour {
    // A private translation fixes the first corner; the first private move then
    // fixes a private axis. The remaining three axes may still be permuted.
    static readonly int[,] image3=new int[6,8];
    static readonly int[] fixedBy=new int[8],stabiliser=new int[Max];
    static void PrepareSymmetry(){
        int index=0;
        for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b){
            int c=3-a-b;
            for(int z=0;z<8;z++){
                int image=((z&1)<<a)|(((z>>1)&1)<<b)|(((z>>2)&1)<<c);
                image3[index,z]=image;
                if(image==z)fixedBy[z]|=1<<index;
            }index++;
        }
    }
    static long anchoredCharts;
    static readonly int[,] pairColours=new int[128,2];
    static readonly int[] fibreSites=new int[128];
    static int Anchor(){
        Array.Clear(pairColours,0,pairColours.Length);Array.Clear(fibreSites,0,fibreSites.Length);
        for(int i=0;i<count;i++){
            int z=guide[positionClass[i]],b=baseSite[i];
            int pair=Math.Min(z,z^7);
            pairColours[b,side[i]]|=1<<pair;fibreSites[b]++;
        }
        int best=-1;
        for(int b=0;b<size;b++){
            if(pop[pairColours[b,0]]<3 || pop[pairColours[b,1]]<3)continue;
            if(best<0 || fibreSites[b]>fibreSites[best])best=b;
        }
        return best;
    }
    static void PrepareChart(){
        if(!Graph4())throw new Exception("A literal donor has no private lift");
        // Normalise the source's private word using its first, second, third
        // and fourth new steps as the highest, lowest and two remaining bits.
        var rename=new int[512];int next=0,z=0;
        guide[0]=0;
        for(int j=1;j<count;j++){
            int step=(bankPath[originalOffset+j-1]^bankPath[originalOffset+j])&axes;
            if(step==0)continue;
            if(rename[step]==0)rename[step]=next++==0?8:1<<(next-2);
            z^=rename[step];guide[positionClass[j]]=z&7;
        }
        for(int j=0;j<classes;j++)domAt[0,j]=255;
        int anchor=Anchor();
        if(anchor>=0){
            // All realisations of a rank-two fibre are isometric. Its source
            // representative fixes the frame for this whole lift.
            ++anchoredCharts;
            for(int i=0;i<count;i++)if(baseSite[i]==anchor)domAt[0,positionClass[i]]=1<<guide[positionClass[i]];
            stabiliser[0]=1;
        }else{
            domAt[0,0]=1;if(firstPrivate>=0)domAt[0,firstPrivate]=1;
            stabiliser[0]=63;
        }
        exhausted=false;calls=0;Assign4(0,-1);
        nodes+=calls;if(exhausted)unknown++;
    }
    static bool Branch4(int depth,int best){
        int choices=domAt[depth,best],permutations=stabiliser[depth];
        // The source value is visited first, then one representative per
        // remaining orbit fixing all prior branching decisions.
        for(int k=-1;k<8;k++){
            int z=k<0?guide[best]:k;
            if((choices&(1<<z))==0)continue;
            for(int p=0;p<6;p++)if((permutations&(1<<p))!=0)choices&=~(1<<image3[p,z]);
            for(int i=0;i<classes;i++)domAt[depth+1,i]=domAt[depth,i];
            domAt[depth+1,best]=1<<z;stabiliser[depth+1]=permutations&fixedBy[z];
            if(Assign4(depth+1,best))return true;
            if(exhausted)return false;
        }
        return false;
    }
}
