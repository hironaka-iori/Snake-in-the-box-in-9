using System;
using System.IO;
using System.Collections.Generic;
using System.Linq;
class Orbit {
    static int[] bits=new int[512];
    static void Main(string[] args){
        var donors=File.ReadAllLines(args[0]).Select(s=>Array.ConvertAll(s.Split(','),int.Parse)).ToArray();
        int[] blocks=Array.ConvertAll(args[2].Split(','),int.Parse);
        int denom=1;foreach(int d in blocks)for(int j=2;j<=d;j++)denom*=j;
        for(int i=1;i<512;i++)bits[i]=bits[i>>1]+(i&1);
        int[] groups=new int[blocks.Length],id=new int[512],weight=new int[512],counts=new int[512],fin=new int[donors.Length],weak=new int[donors.Length];
        var details=new string[donors.Length];for(int k=0;k<fin.Length;k++)fin[k]=9999999;
        int placements=0;
        Action<int,int> assign=null;
        assign=(index,used)=>{
            if(index<blocks.Length){
                for(int m=1;m<512;m++){
                    if(bits[m]!=blocks[index]||(m&used)!=0)continue;
                    if(index>0&&blocks[index]==blocks[index-1]&&m<=groups[index-1])continue;
                    groups[index]=m;assign(index+1,used|m);
                }return;
            }
            Array.Clear(weight,0,512);
            for(int x=0;x<512;x++){
                int rep=x&~used;
                foreach(int m in groups){
                    int ones=bits[x&m],tmp=m;
                    while(ones-->0){rep|=tmp&-tmp;tmp&=tmp-1;}
                }
                id[x]=rep;weight[rep]++;
            }
            for(int v=0;v<512;v++)if(weight[v]!=0)weight[v]=denom/weight[v];
            int anchor=0;foreach(int m in groups)anchor|=m&-m;
            int phase=used;
            while(true){
                if((phase&anchor)==0){placements++;
                    for(int k=0;k<donors.Length;k++){
                        Array.Clear(counts,0,512);int total=0;
                        foreach(int x in donors[k]){int label=id[x^phase];total+=(2*counts[label]+1)*weight[label];counts[label]++;}
                        if(total<fin[k]){fin[k]=total;details[k]=String.Join(",",groups)+" "+phase;}
                        if(total<=130*denom)weak[k]++;
                    }
                }
                if(phase==0)break;phase=(phase-1)&used;
            }
        };
        assign(0,0);
        using(var f=new StreamWriter(args[1])){
            f.WriteLine(placements+" "+denom);
            for(int k=0;k<fin.Length;k++)f.WriteLine(k+" "+fin[k]+" "+weak[k]+" "+details[k]);
        }
    }
}
