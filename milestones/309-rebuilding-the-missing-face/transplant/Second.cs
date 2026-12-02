using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

class Second {
    static int n,sz,stamp,minimum,cap;static int[] sites=new int[224],seen=new int[512],on=new int[512],deg=new int[512];
    static int[] donor,preset,face;static int l,r,basePart,axes;static bool[] selected=new bool[512];
    static int Fit(int x,int y,out int number){
        stamp++;number=0;
        foreach(int v in preset){on[v]=stamp;sites[number++]=v;}
        for(int i=x;i<=y;i++){
            int v=donor[i];if(on[v]==stamp)continue;
            if((v&~axes)==basePart && !selected[v])return 0;
            on[v]=stamp;sites[number++]=v;
        }
        for(int i=0;i<number;i++){
            int v=sites[i],d=0;for(int a=0;a<n;a++)if(on[v^(1<<a)]==stamp && ++d>2)return 0;
            deg[v]=d;
        }
        int found=0,comps=0;
        for(int i=0;i<number;i++){
            int v=sites[i];if(deg[v]>1 || seen[v]==stamp)continue;
            comps++;int prev=-1;
            while(v>=0){seen[v]=stamp;found++;int next=-1;
                for(int a=0;a<n;a++){int u=v^(1<<a);if(u!=prev && on[u]==stamp){next=u;break;}}
                prev=v;v=next;
            }
        }
        return found==number?comps:0;
    }
    static void Main(string[] args){
        n=int.Parse(args[2]);sz=1<<n;minimum=int.Parse(args[3]);cap=int.Parse(args[4]);
        var bank=File.ReadAllLines(args[0]).Select(s=>Array.ConvertAll(s.Split(','),int.Parse)).ToArray();
        using(var o=new StreamWriter(args[5])){
            int id=0;
            foreach(string row in File.ReadAllLines(args[1])){
                string[] parts=row.Split('|');int[] info=Array.ConvertAll(parts[0].Split(','),int.Parse);
                donor=bank[info[0]];l=info[1];r=info[2];axes=info[3];basePart=info[4];
                face=Array.ConvertAll(parts[1].Split(','),int.Parse);
                Array.Clear(selected,0,sz);foreach(int v in face)selected[v]=true;
                preset=donor.Skip(l).Take(r-l+1).Concat(face).Distinct().ToArray();
                var choices=new List<int[]>();
                for(int x=0;x<donor.Length;x++){
                    int end=x<l?l-2:donor.Length-1;
                    if(x>=l && x<r+2 || x+minimum>end)continue;
                    int lo=x+minimum-1,hi=end+1,dummy;
                    while(hi-lo>1){
                        int y=(lo+hi)/2;
                        if(Fit(x,y,out dummy)!=0)lo=y;else hi=y;
                    }
                    if(lo<x+minimum)continue;
                    foreach(int loss in new int[]{0,3,7}){
                        int y=lo-loss;if(y<x+minimum)continue;int count;
                        int k=Fit(x,y,out count);if(k==0)throw new Exception("Nonmonotone union");choices.Add(new int[]{x,y,k,count});
                    }
                }
                foreach(var group in choices.GroupBy(c=>c[2])){
                    var ordered=group.OrderByDescending(c=>c[3]).ThenBy(c=>c[0]).ToArray();
                    foreach(var c in ordered.Take(cap))o.WriteLine(id+" "+String.Join(" ",c));
                    // Additional choices at lower density leave room for joining.
                    foreach(int ix in new int[]{ordered.Length/4,ordered.Length/2,3*ordered.Length/4})
                        if(ix>=cap)o.WriteLine(id+" "+String.Join(" ",ordered[ix]));
                }
                id++;
            }
        }
    }
}
