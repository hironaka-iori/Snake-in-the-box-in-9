using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

class GrowRare{
  class State {public int tip,free,score;public ulong[] block;public State prev;}
  static ulong[,] ball=new ulong[512,8];
  static int[,] nei=new int[512,9];
  static int[] bytePop=new int[256];
  static Random rnd;
  static int Pop(ulong x){return bytePop[(byte)x]+bytePop[(byte)(x>>8)]+bytePop[(byte)(x>>16)]+bytePop[(byte)(x>>24)]+bytePop[(byte)(x>>32)]+bytePop[(byte)(x>>40)]+bytePop[(byte)(x>>48)]+bytePop[(byte)(x>>56)];}
  static int[] Beam(int[] q,int width,int jitter){
    var used=new ulong[8];
    for(int j=0;j<q.Length-1;j++)for(int k=0;k<8;k++)used[k]|=ball[q[j],k];
    var root=new State{tip=q[q.Length-1],block=used,free=512-used.Sum(x=>Pop(x))};
    List<State> frontier=new List<State>{root};
    State deepest=root;
    for(int i=q.Length;i<=193;i++){
      var next=new List<State>();
      foreach(var s in frontier){
        var closed=new ulong[8];int count=s.free;
        for(int k=0;k<8;k++){closed[k]=s.block[k]|ball[s.tip,k];count-=Pop(closed[k]^s.block[k]);}
        for(int a=0;a<9;a++){
          int v=nei[s.tip,a];if((s.block[v>>6]&(1UL<<(v&63)))!=0)continue;
          int degree=0;for(int b=0;b<9;b++){int t=nei[v,b];if((closed[t>>6]&(1UL<<(t&63)))==0)degree++;}
          int score=count*6+Math.Min(3,degree)*3+rnd.Next(jitter);
          next.Add(new State{tip=v,prev=s,free=count,score=score,block=closed});
        }
      }
      if(next.Count==0)break;
      next.Sort((a,b)=>b.score.CompareTo(a.score));
      if(next.Count>width)next.RemoveRange(width,next.Count-width);
      frontier=next;deepest=next[0];
    }
    var append=new List<int>();while(deepest.prev!=null){append.Add(deepest.tip);deepest=deepest.prev;}
    append.Reverse();return q.Concat(append).ToArray();
  }
  public static void Main(string[] args){
    for(int x=1;x<256;x++)bytePop[x]=bytePop[x/2]+x%2;
    for(int x=0;x<512;x++){ball[x,x>>6]|=1UL<<(x&63);for(int a=0;a<9;a++){int v=x^(1<<a);nei[x,a]=v;ball[x,v>>6]|=1UL<<(v&63);}}
    var anchors=File.ReadAllLines(args[0]).Select(t=>Array.ConvertAll(t.Split(','),int.Parse)).ToArray();
    int rounds=int.Parse(args[2]),width=int.Parse(args[3]),seed=int.Parse(args[4]);
    rnd=new Random(seed);int best=0;int[] champion=null;
    using(var wr=new StreamWriter(args[1])){
      for(int t=0;t<rounds;t++){
        int[] q=(int[])(t%3!=0 && champion!=null?champion:anchors[t==0?0:rnd.Next(anchors.Length)]).Clone();
        if(rnd.Next(2)==0)Array.Reverse(q);
        if(t%3!=0 && champion!=null){
          int hard=Array.FindLastIndex(q,x=>x<32);
          int removable=q.Length-1-hard;
          if(removable>0)Array.Resize(ref q,q.Length-rnd.Next(1,Math.Min(removable,46)+1));
        }
        for(int side=0;side<2;side++){q=Beam(q,width,8+rnd.Next(48));Array.Reverse(q);if(q.Length>=193)break;}
        if(q.Length>best){best=q.Length;champion=q;wr.WriteLine(t+" "+String.Join(",",q));wr.Flush();}
        if(best>=193)break;
      }
    }
  }
}
