using System;
partial class Colour {
    // Hamming-distance relations on the three label bits form a closed algebra.
    static readonly int[,] composeDistance=new int[16,16];
    static void CloseTriples(){
        if(composeDistance[1,1]==0){
            for(int p=1;p<16;p++)for(int q=1;q<16;q++)for(int y=0;y<8;y++)if((p&(1<<pop[y]))!=0){
                for(int z=0;z<8;z++)if((q&(1<<pop[y^z]))!=0)composeDistance[p,q]|=1<<pop[z];
            }
        }
        for(int i=0;i<classes;i++)constraint[i,i]=1;
        bool changed=true;
        while(changed){
            changed=false;
            for(int k=0;k<classes;k++)for(int i=0;i<classes;i++){
                int a=constraint[i,k];
                if(i==k || a==15)continue;
                for(int j=i+1;j<classes;j++){
                    int b=constraint[k,j];
                    if(j==k || b==15)continue;
                    int old=constraint[i,j],newValue=old&composeDistance[a,b];
                    if(old==newValue)continue;
                    if(newValue==0)throw new Exception("Inconsistent literal donor");
                    constraint[i,j]=constraint[j,i]=newValue;changed=true;
                }
            }
        }
    }
}
