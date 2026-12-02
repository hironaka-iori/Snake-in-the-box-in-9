using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

// Measure intersections on the 128 sites of a parity by binary masks for all
// 256 translated target sets. Removing the last bit is injective on one parity.
class Overlap {
    static ulong[,] translated=new ulong[512,2];
    static int[][] origins;
    static int[] axes=new int[8], permuted=new int[256], population=new int[256];
    static int[,] best, chosenCode, chosenShift;
    static long[,] attained;
    static int Pop(ulong x) {
        x-=((x>>1)&0x5555555555555555UL);
        x=(x&0x3333333333333333UL)+((x>>2)&0x3333333333333333UL);
        return (int)((((x+(x>>4))&0x0f0f0f0f0f0f0f0fUL)*0x0101010101010101UL)>>56);
    }
    static void Recurse(int k,int used,int code) {
        if(k<8) {
            for(int j=0;j<8;j++)if((used&(1<<j))==0) {
                axes[k]=j;
                for(int x=0;x<(1<<k);x++)permuted[x|(1<<k)]=permuted[x]^(1<<j);
                Recurse(k+1,used|(1<<j),(code<<3)|j);
            }
            return;
        }
        for(int i=0;i<origins.Length;i++) {
            int parity=population[origins[i][0]]&1;
            ulong lo=0,hi=0;
            foreach(int x in origins[i]) {
                int v=permuted[x]&127;
                if(v<64)lo|=1UL<<v;else hi|=1UL<<(v-64);
            }
            for(int t=0;t<256;t++) {
                int b=(population[t]&1)^parity, row=256*parity+t;
                int n=Pop(lo&translated[row,0])+Pop(hi&translated[row,1]);
                if(n<best[i,b])continue;
                if(n>best[i,b]) {best[i,b]=n;attained[i,b]=0;chosenCode[i,b]=code;chosenShift[i,b]=t;}
                attained[i,b]++;
            }
        }
    }
    static void Main(string[] args) {
        var rows=File.ReadAllLines(args[0]).Select(r=>Array.ConvertAll(r.Split(','),int.Parse)).ToArray();
        int[] target=rows[0];origins=rows.Skip(1).ToArray();
        int n=origins.Length;
        best=new int[n,2];attained=new long[n,2];chosenCode=new int[n,2];chosenShift=new int[n,2];
        for(int v=1;v<256;v++)population[v]=population[v>>1]+(v&1);
        for(int t=0;t<256;t++)foreach(int v in target) {
            int u=v^t, p=population[u]&1, small=u&127;
            translated[p*256+t,small>>6]|=1UL<<(small&63);
        }
        Recurse(0,0,0);
        for(int i=0;i<n;i++)for(int b=0;b<2;b++)
            Console.WriteLine(i+" "+b+" "+best[i,b]+" "+attained[i,b]+" "+chosenCode[i,b]+" "+chosenShift[i,b]);
    }
}
