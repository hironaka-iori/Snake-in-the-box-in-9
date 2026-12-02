using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

class Shared {
    const int Min=155;
    const ulong Prime=1000003UL;
    class Place {public int id,mask,start;public int[] word;}
    static Dictionary<ulong,List<Place>> targets=new Dictionary<ulong,List<Place>>();
    static ulong[] powers=new ulong[Min];
    static int[] best;static string[] witness;
    static int[] diffs=new int[200],previous=new int[200],next=new int[200],last=new int[10],maskWord=new int[200];
    static readonly int[] map=new int[10],inverse=new int[10];
    static long windows,hits;
    static void Scan(int[] q,int id,bool store,bool reverse){
        int n=q.Length-1;
        for(int i=0;i<n;i++){
            int d=q[i]^q[i+1],a=0;while((1<<a)!=d)a++;
            diffs[reverse?n-1-i:i]=a+1;
        }
        for(int x=0;x<7;x++)for(int y=x+1;y<8;y++)for(int z=y+1;z<9;z++){
            int mask=(1<<x)|(1<<y)|(1<<z);
            for(int a=0;a<10;a++)last[a]=-1;
            for(int j=0;j<n;j++){
                int a=diffs[j];if((mask&(1<<(a-1)))!=0)a=0;
                maskWord[j]=a;previous[j]=last[a];next[j]=n;if(last[a]>=0)next[last[a]]=j;last[a]=j;
            }
            int[] query=store?maskWord.Take(n).ToArray():null;
            ulong h=0;
            for(int j=0;j<Min;j++)h=h*Prime+(uint)(maskWord[j]==0?0:previous[j]<0?1:j-previous[j]+1);
            for(int i=0;i+Min<=n;i++){
                List<Place> list;
                if(store){
                    if(!targets.TryGetValue(h,out list))targets[h]=list=new List<Place>();
                    list.Add(new Place{id=id,mask=mask,start=i,word=query});
                } else {
                    ++windows;
                    if(targets.TryGetValue(h,out list))foreach(Place k in list){
                        int length=Math.Min(n-i,k.word.Length-k.start);if(length<=best[k.id])continue;
                        Array.Clear(map,0,10);Array.Clear(inverse,0,10);int j=0;
                        for(;j<length;j++){
                            int a=k.word[k.start+j],b=maskWord[i+j];
                            if(a==0 || b==0){if(a!=b)break;continue;}
                            if(map[a]!=0 || inverse[b]!=0){if(map[a]!=b || inverse[b]!=a)break;}
                            else {map[a]=b;inverse[b]=a;}
                        }
                        if(j>=Min){++hits;if(j>best[k.id]){
                            best[k.id]=j;witness[k.id]=String.Join(" ",new int[]{k.id,j,k.mask,k.start,id,mask,i,reverse?1:0});
                        }}
                    }
                }
                int incoming=i+Min;if(incoming>=n)break;
                if(maskWord[i]!=0){
                    h-=powers[Min-1];
                    if(next[i]<incoming)h-=(ulong)(next[i]-i)*powers[Min-1-(next[i]-i)];
                }
                int dig=maskWord[incoming]==0?0:previous[incoming]<=i?1:incoming-previous[incoming]+1;
                h=h*Prime+(uint)dig;
            }
        }
    }
    static int[][] Load(string f){return File.ReadAllLines(f).Select(s=>Array.ConvertAll(s.Split(','),int.Parse)).ToArray();}
    static void Main(string[] args){
        powers[0]=1;for(int i=1;i<Min;i++)powers[i]=powers[i-1]*Prime;
        var probes=Load(args[0]);var sources=Load(args[1]);best=new int[probes.Length];witness=new string[probes.Length];
        for(int i=0;i<probes.Length;i++)Scan(probes[i],i,true,false);
        for(int i=0;i<sources.Length;i++){Scan(sources[i],i,false,false);Scan(sources[i],i,false,true);}
        if(best.Min()<Min)throw new Exception("Lower bound not recovered for every probe");
        File.WriteAllLines(args[2],witness);Console.WriteLine("sources "+sources.Length+" queries "+probes.Length+" windows "+windows+" matching comparisons "+hits);
    }
}
